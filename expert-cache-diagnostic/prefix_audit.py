"""Offline per-decision audit for uniform-cost, atomic expert requests.
Inputs are complete traces, never this module's output at serving time.
An inter-event cache may bypass incoming experts. No prefetch.
"""
import numpy as np
from numba import njit

@njit
def put(a,tag,q,v):
    i=len(a)//2+q
    a[i]=v
    while i>1:
        i//=2
        a[i]=tag[i]+min(a[i*2],a[i*2+1])

@njit
def add(a,tag,q):
    # Add 1 to all indices >= q; queries are global minima.
    i=len(a)//2+q
    a[i]+=1
    while i>1:
        if i%2==0:
            tag[i+1]+=1;a[i+1]+=1
        i//=2
        a[i]=tag[i]+min(a[i*2],a[i*2+1])

@njit
def latest(a):
    i=1;size=len(a)//2
    while i<size:
        i=2*i+int(a[2*i+1]<=a[2*i])
    return i-size

@njit
def earliest(a):
    i=1;size=len(a)//2
    while i<size:
        i=2*i+int(a[2*i+1]<a[2*i])
    return i-size

@njit
def hits_along(x,D):
    n=len(x)
    hit=np.zeros(n,np.int32)
    b=np.zeros(256,np.bool_)
    for t in range(n):
        for e in x[t]:
            if e==256:continue
            hit[t]+=b[e];b[e]=True
        for e in D[t]:
            if e==256:break
            assert b[e]
            b[e]=False
    return hit

@njit
def prices(x,D,cap,hit):
    # t indexes the event itself, D[t] is chosen after that event.
    n=len(x)
    size=1
    while size<n+1:size*=2
    a=np.full(size*2,1000000000,np.int32);b=a.copy()
    d=np.zeros_like(a);e=d.copy()
    put(a,d,n,0);put(b,e,n,0)
    nxt=np.full(256,n+1,np.int32)
    out=np.zeros((n,5),np.int32)
    offset=0
    for t in range(n-1,-1,-1):
        for u in x[t]:
            if u==256:continue
            if nxt[u]<n:add(b,e,nxt[u]+1)
            nxt[u]=t
        birth=cap[t]+b[1]
        put(b,e,t,birth)
        old=a[1]
        offset+=hit[t]
        assert birth-offset>=old
        if t>0:
            out[t-1,3]=t if birth-offset==old else earliest(a)
            out[t-1,4]=latest(a)
            for u in D[t-1]:
                if u==256:break
                if nxt[u]<n:add(a,d,nxt[u]+1)
        put(a,d,t,birth-offset)
        if t>0:
            j=latest(a)
            out[t-1,0]=a[1]-old
            for u in D[t-1]:
                if u==256:break
                out[t-1,1]+=nxt[u]<j
            out[t-1,2]=j-t
            assert out[t-1,0]>=out[t-1,1]
    assert a[1]+offset==b[1]
    assert out[:,0].sum()==b[1]-hit.sum()
    return out,b[1]

@njit
def _guarded(x,D,cap,hit,limit):
    n=len(x)
    a=np.zeros(n+1,np.int32);b=np.zeros(n+1,np.int32)
    da=np.zeros_like(a);db=np.zeros_like(a)
    nxt=np.full(256,n+1,np.int32)
    out=np.zeros((n,5),np.int32)
    offset=0;old=0;stop=n;work=0;peak=0
    for t in range(n-1,-1,-1):
        for u in x[t]:
            if u==256:continue
            if nxt[u]<n:db[nxt[u]+1]+=1
            nxt[u]=t
        if t:
            for u in D[t-1]:
                if u==256:break
                if nxt[u]<n:da[nxt[u]+1]+=1
        v=0;w=0;best=1000000000;value=best;cut=n;left=n;right=n
        # All j > stop are strictly dominated by a shorter prefix.
        # This remains true for every possible initial pool and on all
        # earlier passes, since future updates are nondecreasing in j.
        work+=stop-t
        if work>limit:
            fallback,optimal=prices(x,D,cap,hit)
            return fallback,optimal,work,-1
        peak=max(peak,stop-t)
        last_best=t+1
        for j in range(t+1,stop+1):
            if a[j]==old:left=min(left,j);right=j
            v+=da[j];w+=db[j]
            da[j]=0;db[j]=0
            a[j]+=v;b[j]+=w
            if a[j]<=value:cut=j;value=a[j]
            if b[j]<=best:best=b[j];last_best=j
        stop=last_best
        b[t]=best+cap[t]
        offset+=hit[t];a[t]=b[t]-offset
        if a[t]<value:value=a[t];cut=t
        if t:
            out[t-1,0]=value-old
            out[t-1,3]=t if a[t]==old else left
            out[t-1,4]=right
            out[t-1,2]=cut-t
            for u in D[t-1]:
                if u==256:break
                out[t-1,1]+=nxt[u]<cut
        old=value
    assert out[:,0].sum()==best-hit.sum()
    return out,best,work,peak


def _rows(seq, name):
    result=[]
    for row in seq:
        items=list(row)
        if any(not isinstance(e,(int,np.integer)) or not 0<=e<256 for e in items):
            raise ValueError(name+" must contain expert IDs in [0,255]")
        if len(set(items))!=len(items):
            raise ValueError("duplicate expert inside "+name)
        result.append(set(map(int,items)))
    return result


def _pack(rows):
    a=np.full((len(rows),max(1,max(map(len,rows)))),256,np.uint16)
    for t,row in enumerate(rows):
        a[t,:len(row)]=sorted(row)
    return a


def analyze(events,retained,capacity,*,certificates=True):
    """events[t] and retained[t] are concurrent demand and post-event cache.
    capacity is constant or the n post-event capacities. Start cold.
    Exact loss attribution, conditional on the submitted trajectory. Repair
    suggestions apply to one decision at a time with optimal continuation.
    Do not concatenate those suggestions into an executable policy.
    """
    A=_rows(events,"event")
    S=_rows(retained,"retention set")
    n=len(A)
    if not n or len(S)!=n or n>3000000:
        raise ValueError("expected 1 to 3000000 paired events")
    c=[capacity]*n if isinstance(capacity,(int,np.integer)) else list(capacity)
    if len(c)!=n or any(not isinstance(v,(int,np.integer)) or not 0<=v<=256 for v in c):
        raise ValueError("supply one post-event quota in [0,256] per event")
    D=[];prev=set()
    for t,(a,s) in enumerate(zip(A,S)):
        if len(s)>c[t] or not s<=prev|a:
            raise ValueError(f"infeasible post-event cache at event {t}")
        D.append((prev|a)-s)
        prev=s
    x=_pack(A);d=_pack(D)
    cap=np.array([0]+c[:-1],dtype=np.int32)
    hit=hits_along(x,d)
    limit=n*(x.shape[1]+d.shape[1]+1)*max(1,n.bit_length())
    rows,opt,work,peak=_guarded(x,d,cap,hit,limit)
    info=dict(misses=sum(map(len,A))-int(hit.sum()),
              optimal_misses=sum(map(len,A))-int(opt),
              extra_misses=int(rows[:,0].sum()),
              losses=rows[:,0].tolist(),single_losses=rows[:,1].tolist(),
              used_fallback=(peak<0))
    if not certificates:return info
    cert=[None]*n
    nex=[n+1]*256
    for t in range(n-1,-1,-1):
        loss=int(rows[t,0])
        a,b=map(int,rows[t,3:5])
        inc=sorted(e for e in D[t] if nex[e]<a)
        dec=sorted(e for e in S[t] if nex[e]>=b)
        if loss==0:inc=[];dec=[]
        swaps=None
        if len(S[t])==min(c[t],len(S[t])+len(D[t])):
            take=sorted(D[t],key=lambda e:(nex[e],e))[:loss]
            evict=sorted(S[t],key=lambda e:(-nex[e],e))[:loss]
            assert len(take)==len(evict)==loss
            swaps=list(zip(evict,take))
        cert[t]=dict(gainful_in=inc,gainful_out=dec,minimum_repair=swaps)
        for u in A[t]:nex[u]=t
    info["certificates"]=cert
    return info

