-- SPDX-License-Identifier: MIT
import Std

/-! A degree-preserving compression of matching rows in a binary matrix.
The pattern columns come first after a fixed column permutation.
The remaining columns are unrestricted. Indices are zero-based.
The final section treats deletion and repacking for a fixed bin capacity. -/
namespace InferenceMath

def total : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => total n f + f n

theorem total_mono {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i ≤ g i) : total n f ≤ total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem total_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, i < n → f i = g i) : total n f = total n g :=
  Nat.le_antisymm (total_mono fun i hi => by have := h i hi; omega) (total_mono fun i hi => by have := h i hi; omega)

theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, ih]
    omega

def atom (a w i : Nat) := if i = a then w else 0

theorem total_atom (n a w : Nat) :
    total n (atom a w) = if a < n then w else 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih]
    unfold atom
    by_cases e : n = a <;> by_cases l : a < n <;> simp [e, l] <;> omega

abbrev Bits := Nat → Bool
def bit (v : Bits) (i : Nat) := (v i).toNat
def weight (m : Nat) (v : Bits) := total m (bit v)

theorem bit_le (v : Bits) (i : Nat) : bit v i ≤ 1 := by
  unfold bit
  cases v i <;> decide

theorem weight_congr {m : Nat} {a b : Bits}
    (h : ∀ j, j < m → a j = b j) : weight m a = weight m b := by
  exact total_congr fun j hj => by simp [bit, h j hj]

/-- Transfer exactly z ones while preserving every two-row column sum. -/
theorem transfer (m : Nat) (a b : Bits) (z : Nat)
    (h : weight m b + z ≤ weight m a) :
    ∃ A B : Bits, weight m A + z = weight m a ∧ weight m B = weight m b + z ∧
      ∀ j, bit A j + bit B j = bit a j + bit b j := by
  induction m with
  | zero =>
    have hz : z = 0 := by simpa [weight, total] using h
    exact ⟨a, b, by simp [hz], by simp [hz], fun _ => rfl⟩
  | succ m ih =>
    by_cases small : weight m b + z ≤ weight m a
    · obtain ⟨A, B, ha, hb, same⟩ := ih small
      let x : Bits := fun j => if j = m then a j else A j
      let y : Bits := fun j => if j = m then b j else B j
      have hx : weight m x = weight m A := weight_congr fun j hj => by
        simp [x, Nat.ne_of_lt hj]
      have hy : weight m y = weight m B := weight_congr fun j hj => by
        simp [y, Nat.ne_of_lt hj]
      have step (v : Bits) : weight (m+1) v = weight m v + bit v m := rfl
      refine ⟨x, y, ?_, ?_, ?_⟩
      · rw [step, step, hx]
        have e : bit x m = bit a m := by simp [bit, x]
        omega
      · rw [step, step, hy]
        have e : bit y m = bit b m := by simp [bit, y]
        omega
      · intro j
        by_cases eq : j = m
        · simp [x, y, eq, bit]
        · simpa [bit, x, y, eq] using same j
    · have t := bit_le a m
      have step (v : Bits) : weight (m+1) v = weight m v + bit v m := rfl
      rw [step, step] at h
      exact ⟨b, a, by rw [step, step]; omega, by rw [step, step]; omega,
        fun j => Nat.add_comm _ _⟩

structure Row where
  fixed : Bits
  free : Bits

def deg (b f : Nat) (r : Row) := weight b r.fixed + weight f r.free
def pairOK (b f : Nat) (a c x y : Row) : Prop :=
  deg b f x = deg b f a ∧ deg b f y = deg b f c ∧
  (∀ j, bit x.fixed j + bit y.fixed j = bit a.fixed j + bit c.fixed j) ∧
  (∀ j, bit x.free j + bit y.free j = bit a.free j + bit c.free j)

theorem exchange (b f : Nat) (a c : Row)
    (ok : weight f c.free + weight b c.fixed ≤ weight f a.free + weight b a.fixed)
    (w : weight b a.fixed ≤ weight b c.fixed) :
    ∃ x y, pairOK b f a c x y ∧ y.fixed = a.fixed := by
  let z := weight b c.fixed - weight b a.fixed
  have avail : weight f c.free + z ≤ weight f a.free := by unfold z; omega
  obtain ⟨A, B, ha, hb, sums⟩ := transfer f a.free c.free z avail
  refine ⟨⟨c.fixed, A⟩, ⟨a.fixed, B⟩, ?_, rfl⟩
  unfold pairOK deg
  dsimp only
  unfold z at ha hb
  exact ⟨by omega, by omega, fun j => Nat.add_comm _ _, sums⟩

theorem reverse_exchange (b f : Nat) (a c : Row)
    (ok : deg b f a ≤ deg b f c)
    (w : weight b c.fixed ≤ weight b a.fixed) :
    ∃ x y, pairOK b f a c x y ∧ y.fixed = a.fixed := by
  let z := weight b a.fixed - weight b c.fixed
  have avail : weight f a.free + z ≤ weight f c.free := by
    unfold deg at ok
    unfold z
    omega
  obtain ⟨B, A, hb, ha, sums⟩ := transfer f c.free a.free z avail
  refine ⟨⟨c.fixed, A⟩, ⟨a.fixed, B⟩, ?_, rfl⟩
  unfold pairOK deg
  dsimp only
  unfold z at ha hb
  refine ⟨by omega, by omega, fun j => Nat.add_comm _ _, ?_⟩
  intro j
  have := sums j
  omega

abbrev Matrix := Nat → Row

def Same (n b f : Nat) (a c : Matrix) : Prop :=
  (∀ i, i < n → deg b f (c i) = deg b f (a i)) ∧
  (∀ j, j < b → total n (fun i => bit (c i).fixed j) =
    total n (fun i => bit (a i).fixed j)) ∧
  (∀ j, j < f → total n (fun i => bit (c i).free j) =
    total n (fun i => bit (a i).free j))

theorem same_refl (n b f : Nat) (A : Matrix) : Same n b f A A :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem same_trans {n b f : Nat} {A B C : Matrix}
    (u : Same n b f A B) (v : Same n b f B C) : Same n b f A C :=
  ⟨fun i hi => (v.1 i hi).trans (u.1 i hi),
   fun j hj => (v.2.1 j hj).trans (u.2.1 j hj),
   fun j hj => (v.2.2 j hj).trans (u.2.2 j hj)⟩

def replace (A : Matrix) (a c : Nat) (x y : Row) : Matrix :=
  fun i => if i = a then x else if i = c then y else A i

theorem replace_sum (A : Matrix) (n a c : Nat) (x y : Row) (u : Row → Nat)
    (ha : a < n) (hc : c < n) (ne : a ≠ c)
    (pair : u x + u y = u (A a) + u (A c)) :
    total n (fun i => u (replace A a c x y i)) = total n (fun i => u (A i)) := by
  let L := fun i => u (replace A a c x y i)
  let R := fun i => u (A i)
  have e : total n (fun i => L i + atom a (R a) i + atom c (R c) i) =
      total n (fun i => R i + atom a (u x) i + atom c (u y) i) := by
    apply total_congr
    intro i _
    by_cases ea : i = a
    · simp [L, R, replace, atom, ea, ne, Nat.add_comm]
    by_cases ec : i = c
    · simp [L, R, replace, atom, ec, Ne.symm ne, Nat.add_comm]
    simp [L, R, atom, replace, ea, ec]
  simp only [total_add, total_atom, ha, hc, ↓reduceIte] at e
  change total n L = total n R
  change u x + u y = R a + R c at pair
  omega

theorem replace_same (A : Matrix) (n b f a c : Nat) (x y : Row)
    (ha : a < n) (hc : c < n) (ne : a ≠ c)
    (pair : pairOK b f (A a) (A c) x y) :
    Same n b f A (replace A a c x y) := by
  refine ⟨?_, fun j _ => replace_sum A n a c x y (fun r => bit r.fixed j)
      ha hc ne (pair.2.2.1 j), fun j _ => replace_sum A n a c x y (fun r => bit r.free j)
      ha hc ne (pair.2.2.2 j)⟩
  intro i _
  by_cases e : i = a
  · simpa [replace, e] using pair.1
  by_cases w : i = c
  · simpa [replace, w, Ne.symm ne] using pair.2.1
  simp [replace, e, w]

def matchesAt (b : Nat) (p : Bits) (A : Matrix) (i : Nat) : Prop :=
  ∀ j, j < b → (A i).fixed j = p j

open Classical in
noncomputable def hit (b : Nat) (p : Bits) (A : Matrix) (l r i : Nat) : Nat :=
  if l ≤ i ∧ i < r ∧ matchesAt b p A i then 1 else 0

noncomputable def hits (n b : Nat) (p : Bits) (A : Matrix) (l r : Nat) :=
  total n (hit b p A l r)

def Sorted (n b f : Nat) (A : Matrix) :=
  ∀ i k, i ≤ k → k < n → deg b f (A i) ≤ deg b f (A k)

theorem hits_bound {n b l r : Nat} {p : Bits} {A : Matrix}
    (lr : l ≤ r) (rn : r ≤ n) : hits n b p A l r ≤ r-l := by
  have aux (m : Nat) : total m (hit b p A l r) ≤ min m r - l := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [total]
      unfold hit at *
      split <;> omega
  unfold hits
  have := aux n
  omega

theorem trim_miss {n b l r u v e : Nat} {p : Bits} {A : Matrix}
    (drop : ∀ i, l ≤ i → i < r → i ≠ e → u ≤ i ∧ i < v)
    (miss : ¬ matchesAt b p A e) :
    hits n b p A l r ≤ hits n b p A u v := by
  apply total_mono
  intro i _
  unfold hit
  by_cases eq : i = e
  · simp [eq, miss]
  split
  · rename_i hi
    obtain ⟨h₁,h₂⟩ := drop i hi.1 hi.2.1 eq
    simp [h₁, h₂, hi.2.2]
  · omega

theorem trim_exchange {n b l r u v e z : Nat} {p : Bits} {A : Matrix} {x y : Row}
    (drop : ∀ i, l ≤ i → i < r → i ≠ e → u ≤ i ∧ i < v)
    (en : e < n) (zn : z < n) (ne : z ≠ e) (uz : u ≤ z) (zv : z < v)
    (matchE : matchesAt b p A e) (missZ : ¬ matchesAt b p A z)
    (eq : y.fixed = (A e).fixed) :
    hits n b p A l r ≤ hits n b p (replace A e z x y) u v := by
  let B := replace A e z x y
  have mw : matchesAt b p B z := by
    intro j hj
    simpa [B, replace, ne, eq] using matchE j hj
  let F := hit b p A l r
  let G := hit b p B u v
  have h : total n (fun i => F i + atom z 1 i) ≤ total n (fun i => G i + atom e 1 i) := by
    apply total_mono
    intro i _
    by_cases iz : i = z
    · simp [iz, F, G, atom, hit, missZ, ne, uz, zv, mw]
    by_cases ie : i = e
    · unfold F G hit atom
      simp only [ie, Ne.symm ne, ↓reduceIte]
      split <;> omega
    have same : matchesAt b p B i ↔ matchesAt b p A i := by
      simp [matchesAt, B, replace, ie, iz]
    simp only [F, G, hit, same, atom, ie, iz, ↓reduceIte]
    split
    · rename_i h
      obtain ⟨s₁,s₂⟩ := drop i h.1 h.2.1 ie
      simp [s₁,s₂,same.mpr h.2.2]
    · omega
  simp only [total_add,total_atom,zn,en,↓reduceIte] at h
  exact Nat.le_of_add_le_add_right h

theorem same_sorted {n b f : Nat} {A B : Matrix}
    (u : Same n b f A B) (ord : Sorted n b f A) : Sorted n b f B := by
  intro i k le kn
  rw [u.1 i (by omega), u.1 k kn]
  exact ord i k le kn

theorem trim {n b f l r : Nat} {p : Bits} {A : Matrix}
    (ord : Sorted n b f A) (lr : l < r) (rn : r ≤ n)
    (gap : ∃ z, l ≤ z ∧ z < r ∧ ¬ matchesAt b p A z) :
    ∃ (B : Matrix) (u v : Nat), Same n b f A B ∧ u ≤ v ∧ v ≤ n ∧
      v-u < r-l ∧ hits n b p A l r ≤ hits n b p B u v := by
  by_cases left : matchesAt b p A l
  case neg =>
    exact ⟨A, l+1, r, same_refl .., lr, rn, by omega,
      trim_miss (fun i h k e => by omega) left⟩
  by_cases right : matchesAt b p A (r-1)
  case neg =>
    exact ⟨A, l, r-1, same_refl .., by omega, by omega, by omega,
      trim_miss (fun i h k e => by omega) right⟩
  obtain ⟨z, lz, zr, miss⟩ := gap
  have nz : z ≠ l := fun e => miss (e.symm ▸ left)
  have nr : z ≠ r-1 := fun e => miss (e.symm ▸ right)
  have wl : weight b (A l).fixed = weight b p := weight_congr left
  have wr : weight b (A (r-1)).fixed = weight b p := weight_congr right
  by_cases le : weight b p ≤ weight b (A z).fixed
  · have o := ord z (r-1) (by omega) (by omega)
    unfold deg at o
    obtain ⟨x, y, h, eq⟩ := exchange b f (A (r-1)) (A z) (by omega) (by omega)
    exact ⟨replace A (r-1) z x y, l, r-1,
      replace_same A n b f (r-1) z x y (by omega) (by omega) (by omega) h,
      by omega, by omega, by omega,
      trim_exchange (fun i p₁ p₂ ne => by omega) (by omega) (by omega) nr
        lz (by omega) right miss eq⟩
  · obtain ⟨x, y, h, eq⟩ := reverse_exchange b f (A l) (A z)
      (ord l z lz (by omega)) (by omega)
    exact ⟨replace A l z x y, l+1, r,
      replace_same A n b f l z x y (by omega) (by omega) (by omega) h,
      by omega, rn, by omega,
      trim_exchange (fun i p₁ p₂ ne => by omega) (by omega) (by omega) nz
        (by omega) zr left miss eq⟩

theorem compress_window (n b f t : Nat) (p : Bits) (w : Nat)
    (A : Matrix) (l r : Nat) (ord : Sorted n b f A)
    (lr : l ≤ r) (rn : r ≤ n) (width : r-l = w)
    (enough : t ≤ hits n b p A l r) :
    ∃ (B : Matrix) (s : Nat), Same n b f A B ∧ s+t ≤ n ∧
      ∀ i, s ≤ i → i < s+t → matchesAt b p B i := by
  induction w using Nat.strongRecOn generalizing A l r with
  | ind w ih =>
    by_cases gap : ∃ z, l ≤ z ∧ z < r ∧ ¬ matchesAt b p A z
    · have lt : l < r := by obtain ⟨z, h, k, _⟩ := gap; omega
      obtain ⟨C, u, v, same, uv, vn, smaller, more⟩ := trim ord lt rn gap
      obtain ⟨B, j, good, bound, ok⟩ := ih (v-u) (by omega) C u v
        (same_sorted same ord) uv vn rfl (Nat.le_trans enough more)
      exact ⟨B, j, same_trans same good, bound, ok⟩
    · have bound := Nat.le_trans enough (hits_bound lr rn)
      refine ⟨A, l, same_refl .., by omega, ?_⟩
      intro i a c
      exact Classical.byContradiction fun bad => gap ⟨i,a,by omega,bad⟩

/-- If t rows match, some realization with the same margins has a
    contiguous block of t matches in degree order. -/
theorem consecutive_rows (n b f t : Nat) (p : Bits) (A : Matrix)
    (ord : Sorted n b f A) (enough : t ≤ hits n b p A 0 n) :
    ∃ (B : Matrix) (s : Nat), Same n b f A B ∧ s+t ≤ n ∧
      ∀ i, s ≤ i → i < s+t → matchesAt b p B i :=
  compress_window n b f t p n A 0 n ord (Nat.zero_le _) (Nat.le_refl _)
    (Nat.sub_zero n) enough

end InferenceMath
#print axioms InferenceMath.consecutive_rows

namespace InferenceMath

def loss (p c u r : Nat) := min r (c + u) - min (r-p) u

theorem loss_mono {p c u x y : Nat} (pc : p ≤ c) (px : p ≤ x) (xy : x ≤ y) :
    loss p c u x ≤ loss p c u y := by
  unfold loss
  omega

theorem loss_anti {p c u x y : Nat} (cp : c ≤ p) (px : p ≤ x) (xy : x ≤ y) :
    loss p c u y ≤ loss p c u x := by
  unfold loss
  omega

/-- A sum on a consecutive block can be indexed relative to its first row. -/
theorem block_sum (n s t : Nat) (g : Nat → Nat) (st : s+t ≤ n) :
    total n (fun i => if s ≤ i ∧ i < s+t then g i else 0) =
    total t (fun j => g (s+j)) := by
  induction t with
  | zero =>
    have z : ∀ i : Nat, ¬ (s ≤ i ∧ i < s+0) := fun i => by omega
    simp only [z, ↓reduceIte, total]
    clear st
    induction n <;> simp_all [total]
  | succ t ih =>
    let old := fun i => if s ≤ i ∧ i < s+t then g i else 0
    have eq : total n (fun i => if s ≤ i ∧ i < s+(t+1) then g i else 0) =
        total n (fun i => old i + atom (s+t) (g (s+t)) i) := by
      apply total_congr
      intro i _
      by_cases h : i = s+t
      · subst i
        simp [old, atom]
      · have e : i < s+(t+1) ↔ i < s+t := by omega
        simp [e, old, atom, h]
    have hl : s+t < n := by omega
    have ep : total n old = total t (fun j => g (s+j)) := ih (by omega)
    rw [eq, total_add, total_atom, ep]
    simp [hl, total]

def capacity (n t p s c u : Nat) (r : Nat → Nat) : Nat :=
  total n (fun i => if s ≤ i ∧ i < s+t then min (r i-p) u else min (r i) (c+u))

theorem capacity_balance (n t p s c u : Nat) (r : Nat → Nat) (st : s+t ≤ n) :
    capacity n t p s c u r + total t (fun j => loss p c u (r (s+j))) =
    total n (fun i => min (r i) (c+u)) := by
  have eq := block_sum n s t (fun i => loss p c u (r i)) st
  unfold capacity
  rw [← eq, ← total_add]
  apply total_congr
  intro i _
  unfold loss
  split <;> omega

/-- The degree and cut conditions of equation (1) in the margin-pattern note.
    Demand depends on c,u and the fixed t, but is the same for all starts. -/
def passes (n b f t p : Nat) (r : Nat → Nat) (demand : Nat → Nat → Nat) (s : Nat) :=
  s+t ≤ n ∧ (∀ j, j < t → p ≤ r (s+j) ∧ r (s+j) ≤ p+f) ∧
    ∀ c u, c ≤ b → u ≤ f → demand c u ≤ capacity n t p s c u r

/-- All intermediate starts pass the same inequalities as the two endpoints. -/
theorem cut_interval {n b f t p a s z : Nat} {r : Nat → Nat}
    {demand : Nat → Nat → Nat}
    (sorted : ∀ i j, i ≤ j → j < n → r i ≤ r j)
    (left : passes n b f t p r demand a) (right : passes n b f t p r demand z)
    (as' : a ≤ s) (sz : s ≤ z) : passes n b f t p r demand s := by
  have zn := right.1
  have sn : s+t ≤ n := by omega
  have le₁ (j : Nat) (hj : j < t) : r (a+j) ≤ r (s+j) :=
    sorted _ _ (by omega) (by omega)
  have le₂ (j : Nat) (hj : j < t) : r (s+j) ≤ r (z+j) :=
    sorted _ _ (by omega) (by omega)
  have eligible (j : Nat) (hj : j < t) : p ≤ r (s+j) ∧ r (s+j) ≤ p+f :=
    ⟨Nat.le_trans (left.2.1 j hj).1 (le₁ j hj), Nat.le_trans (le₂ j hj) (right.2.1 j hj).2⟩
  refine ⟨sn, eligible, ?_⟩
  intro c u cb uf
  have bs := capacity_balance n t p s c u r sn
  by_cases pc : p ≤ c
  · have bz := capacity_balance n t p z c u r zn
    have ok := right.2.2 c u cb uf
    have le : total t (fun j => loss p c u (r (s+j))) ≤
        total t (fun j => loss p c u (r (z+j))) :=
      total_mono fun j hj => loss_mono pc (eligible j hj).1 (le₂ j hj)
    omega
  · have ba := capacity_balance n t p a c u r left.1
    have ok := left.2.2 c u cb uf
    have le : total t (fun j => loss p c u (r (s+j))) ≤
        total t (fun j => loss p c u (r (a+j))) :=
      total_mono fun j hj => loss_anti (by omega) (left.2.1 j hj).1 (le₁ j hj)
    omega

end InferenceMath
#print axioms InferenceMath.cut_interval

/-! The deletion lemma for packing whole jobs in bins of capacity C-1. -/
namespace InferenceMath.Packing

theorem total_const (n c : Nat) : total n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Nat.succ_mul]

theorem total_scale (n c : Nat) (v : Nat → Nat) :
    total n (fun j => c*v j) = c*total n v := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, total, Nat.mul_add]

theorem transpose (n m : Nat) (g : Nat → Nat → Nat) :
    total n (fun i => total m (g i)) = total m (fun j => total n (fun i => g i j)) := by
  induction n with
  | zero => simp only [total, total_const, Nat.mul_zero]
  | succ n ih =>
    simp only [total, ih, total_add]

abbrev Vec := Nat → Nat

def load (n : Nat) (size a : Vec) (j : Nat) :=
  total n (fun i => atom (a i) (size i) j)

def items (n : Nat) (a : Vec) (j : Nat) := load n (fun _ => 1) a j

theorem conservation {n k : Nat} (size a : Vec) (valid : ∀ i, i < n → a i ≤ k) :
    total (k+1) (load n size a) = total n size := by
  have eq := transpose n (k+1) (fun i => atom (a i) (size i))
  rw [← show total n (fun i => total (k+1) (atom (a i) (size i))) =
    total (k+1) (load n size a) from eq]
  apply total_congr
  intro i hi
  have h : a i < k+1 := Nat.lt_succ_of_le (valid i hi)
  simp [total_atom,h]

/-- The last bin, numbered k, acts as the deletion set when only the
    first k bins are constrained. -/
def Valid (n k C : Nat) (size a : Vec) : Prop :=
  (∀ i, i < n → a i ≤ k) ∧ (∀ j, j < k → load n size a j < C)

def Packs (n k C : Nat) (size a : Vec) : Prop :=
  Valid n k C size a ∧ load n size a k < C

def swapBins (a : Vec) (k j : Nat) : Vec :=
  fun i => if a i = j then k else if a i = k then j else a i

theorem swap_load (n : Nat) (size a : Vec) (k j t : Nat) :
    load n size (swapBins a k j) t =
      load n size a (if t = j then k else if t = k then j else t) := by
  apply total_congr
  intro i _
  unfold swapBins atom
  grind

theorem swap_ok {n k C : Nat} {size a : Vec} (ok : Packs n k C size a)
    {j : Nat} (hj : j ≤ k) : Packs n k C size (swapBins a k j) := by
  have all (t : Nat) (ht : t ≤ k) : load n size a t < C := by
    by_cases h : t = k
    · exact h.symm ▸ ok.2
    · exact ok.1.2 t (by omega)
  have loads (t : Nat) (ht : t ≤ k) : load n size (swapBins a k j) t < C := by
    rw [swap_load]
    apply all
    split <;> first | omega | (split <;> omega)
  refine ⟨⟨?_,fun i h => loads i (by omega)⟩,loads k (Nat.le_refl _)⟩
  intro i h
  have := ok.1.1 i h
  unfold swapBins
  split <;> first | omega | (split <;> omega)

theorem smallest {n k C : Nat} {size : Vec} (existsA : ∃ a, Packs n k C size a) :
    ∃ a, Packs n k C size a ∧ ∀ b, Packs n k C size b →
      load n size a k ≤ load n size b k := by
  obtain ⟨a,ok⟩ := existsA
  generalize eq : load n size a k = w
  induction w using Nat.strongRecOn generalizing a with
  | ind w ih =>
    by_cases h : ∃ b, Packs n k C size b ∧ load n size b k < w
    · obtain ⟨b,hb,lt⟩ := h
      exact ih _ lt b hb rfl
    · exact ⟨a,ok,fun b hb => Nat.le_of_not_gt (fun lt => h ⟨b,hb,by omega⟩)⟩

def moved (a : Vec) (i j : Nat) : Vec := fun t => if t = i then j else a t

theorem move_load {n k i : Nat} (size a : Vec) (j t : Nat)
    (hi : i < n) (ai : a i = k) :
    load n size (moved a i j) t + atom k (size i) t =
      load n size a t + atom j (size i) t := by
  have eq : total n (fun z =>
        atom (moved a i j z) (size z) t + atom i (atom k (size i) t) z) =
      total n (fun z => atom (a z) (size z) t + atom i (atom j (size i) t) z) := by
    apply total_congr
    intro z _
    by_cases h : z = i
    · subst z
      simp [moved, atom, ai, Nat.add_comm]
    · simp [moved, atom, h]
  simp only [total_add, total_atom, hi, ↓reduceIte] at eq
  exact eq

theorem immovable {n k C : Nat} {size a : Vec} (ok : Packs n k C size a)
    (positive : ∀ i, i < n → 0 < size i)
    (best : ∀ b, Packs n k C size b → load n size a k ≤ load n size b k)
    {i j : Nat} (hi : i < n) (hj : j < k) (ai : a i = k) :
    C ≤ load n size a j + size i := by
  apply Nat.le_of_not_gt
  intro room
  have down := move_load size a j k hi ai
  have ne : k ≠ j := by omega
  simp [atom,ne] at down
  have pk : Packs n k C size (moved a i j) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro z hz
      have := ok.1.1 z hz
      unfold moved
      split <;> omega
    · intro t ht
      have eq := move_load size a j t hi ai
      have nt : t ≠ k := by omega
      by_cases same : t = j
      · subst t
        simp [atom,nt] at eq
        omega
      · simp [atom,nt,same] at eq
        exact eq ▸ ok.1.2 t ht
    · have := ok.2
      omega
  have := best _ pk
  have pos := positive i hi
  omega

/-- A lightest bin with at least d items cannot send even one of them
    to any of the other bins. Sum those d or more obstructions. -/
theorem load_bound {n k C d : Nat} {size a : Vec} (ok : Packs n k C size a)
    (positive : ∀ i, i < n → 0 < size i)
    (best : ∀ b, Packs n k C size b → load n size a k ≤ load n size b k)
    (cnt : d ≤ items n a k) {j : Nat} (hj : j < k) :
    d*C ≤ load n size a k + d*load n size a j := by
  have h : total n (fun i => (C-load n size a j)*atom (a i) 1 k) ≤
      total n (fun i => atom (a i) (size i) k) := by
    apply total_mono
    intro i hi
    by_cases eq : a i = k
    · have e := immovable ok positive best hi hj eq
      simp [atom,eq]
      omega
    · simp [atom,Ne.symm eq]
  rw [total_scale] at h
  change (C-load n size a j)*items n a k ≤ load n size a k at h
  have h₁ := Nat.le_trans (Nat.mul_le_mul_left _ cnt) h
  have h₂ := ok.1.2 j hj
  have h₃ := Nat.sub_add_cancel (Nat.le_of_lt h₂)
  have h₄ := congrArg (fun v => v*d) h₃
  grind

theorem weighted_bound {n k C d : Nat} {size a : Vec} (ok : Packs n k C size a)
    (positive : ∀ i, i < n → 0 < size i)
    (best : ∀ b, Packs n k C size b → load n size a k ≤ load n size b k)
    (cnt : d ≤ items n a k) :
    k*d*C + d*load n size a k ≤ d*total n size + k*load n size a k := by
  have sum : total k (fun _ => d*C) ≤
      total k (fun j => load n size a k + d*load n size a j) :=
    total_mono (fun _ hj => load_bound ok positive best cnt hj)
  rw [total_const, total_add, total_const, total_scale] at sum
  have eq := conservation size a ok.1.1
  rw [total] at eq
  rw [← eq]
  grind

theorem arithmetic_step {k C d q V w : Nat}
    (hp : 0 < d) (hq : 2 ≤ q)
    (mass : V+q*C < (k+1)*C) (light : (k+1)*w ≤ V)
    (bound : k*d*C + d*w ≤ d*V + k*w) :
    q*(d+1) ≤ k := by
  have vk : V < k*C := by
    have aux := Nat.mul_le_mul_right C hq
    grind
  have dk : d < k := by
    apply Nat.lt_of_not_ge
    intro le
    have a := Nat.mul_le_mul_right w le
    have u := Nat.mul_lt_mul_of_pos_left vk hp
    grind
  have part : d*C*(k+1) ≤ (d+1)*V := by
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt dk)
    have h₁ := Nat.mul_le_mul_left s light
    have h₂ := Nat.mul_le_mul_left (k+1) bound
    have pos : 0 < k := by omega
    apply Nat.le_of_mul_le_mul_left _ pos
    subst k
    grind
  have cut := Nat.mul_lt_mul_of_pos_left mass (Nat.succ_pos d)
  have base : (q*(d+1))*C < (k+1)*C := by grind
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right base)

/-- A lower bound d on deletions to fit k bins forces a lower bound
    on both the bin count and the number n of eligible items. -/
theorem deletion_bound {n k C d q : Nat} {size : Vec}
    (positive : ∀ i, i < n → 0 < size i)
    (possible : ∃ a, Packs n k C size a)
    (mustDrop : ∀ a, Valid n k C size a → d ≤ items n a k)
    (hp : 0 < d) (hq : 2 ≤ q)
    (mass : total n size + q*C < (k+1)*C) :
    q*(d+1) ≤ k ∧ d*(q*(d+1)+1) ≤ n := by
  obtain ⟨a,ok,best⟩ := smallest possible
  have counts (j : Nat) (hj : j < k+1) : d ≤ items n a j := by
    have z := mustDrop _ (swap_ok ok (Nat.le_of_lt_succ hj)).1
    unfold items at *
    rw [swap_load] at z
    by_cases h : k = j
    · subst j; simpa using z
    · simpa [h] using z
  have lightest (j : Nat) (hj : j < k+1) : load n size a k ≤ load n size a j := by
    have z := best _ (swap_ok ok (Nat.le_of_lt_succ hj))
    rw [swap_load] at z
    by_cases h : k = j
    · subst j; exact Nat.le_refl _
    · simpa [h] using z
  have light : total (k+1) (fun _ => load n size a k) ≤
      total (k+1) (load n size a) := total_mono lightest
  rw [total_const, conservation size a ok.1.1] at light
  have bound := weighted_bound ok positive best (mustDrop a ok.1)
  have main := arithmetic_step hp hq mass light bound
  have count : total (k+1) (fun _ => d) ≤
      total (k+1) (load n (fun _ => 1) a) := total_mono counts
  rw [total_const, conservation _ a ok.1.1, total_const, Nat.mul_one, Nat.mul_comm] at count
  exact ⟨main, Nat.le_trans (Nat.mul_le_mul_left d (Nat.succ_le_succ main)) count⟩

end InferenceMath.Packing
#print axioms InferenceMath.Packing.deletion_bound

namespace InferenceMath.Packing

/-- The small-count regime permits repacking without deleting any item. -/
theorem repack {n k C q : Nat} {size : Vec}
    (positive : ∀ i, i < n → 0 < size i)
    (possible : ∃ a, Packs n k C size a)
    (hq : 2 ≤ q) (mass : total n size + q*C < (k+1)*C) (small : n ≤ 2*q) :
    ∃ a, Valid n k C size a ∧ ∀ i, i < n → a i < k := by
  have ex : ∃ a, Valid n k C size a ∧ items n a k = 0 := by
    apply Classical.byContradiction
    intro h
    have needs : ∀ a, Valid n k C size a → 1 ≤ items n a k := by
      intro a ha
      have : items n a k ≠ 0 := fun hz => h ⟨a,ha,hz⟩
      omega
    have z := (deletion_bound positive possible needs (by decide) hq mass).2
    omega
  obtain ⟨a, ha, zero⟩ := ex
  refine ⟨a,ha,?_⟩
  intro i hi
  have le := ha.1 i hi
  apply Nat.lt_of_le_of_ne le
  intro eq
  have h : total n (atom i 1) ≤ items n a k := by
    apply total_mono
    intro j _
    by_cases he : j = i
    · simp [atom,he,eq]
    · simp [atom,he]
  rw [total_atom,zero] at h
  simp [hi] at h

theorem total_append (n t : Nat) (f : Vec) :
    total (n+t) f = total n f + total t (fun i => f (n+i)) := by
  induction t with
  | zero => simp [total]
  | succ t ih =>
    rw [← Nat.add_assoc, total, ih, total, Nat.add_assoc]

theorem round_robin (d k j : Nat) (hj : j < k+1) :
    items (d*(k+1)) (fun i => i % (k+1)) j = d := by
  induction d with
  | zero => simp [items,load,total]
  | succ d ih =>
    unfold items load at *
    rw [Nat.succ_mul,total_append,ih]
    have eq : total (k+1) (fun i => atom ((d*(k+1)+i) % (k+1)) 1 j) =
        total (k+1) (atom j 1) := by
      apply total_congr
      intro i hi
      have u : (d*(k+1)+i) % (k+1) = i := by
        rw [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp [u,atom,eq_comm]
    rw [eq,total_atom]
    simp [hj]

theorem constant_load (n k a : Nat) (v : Vec) :
    load n (fun _ => a) v k = a * items n v k := by
  unfold items load
  rw [← total_scale]
  apply total_congr
  intro i _
  unfold atom
  split <;> simp

/-- Uniform items attain the count threshold for each q,d. In k+1 bins
    round-robin placement works. Restricting to k bins costs exactly d items. -/
theorem sharp_count (q d : Nat) :
    let k := q*(d+1)
    let n := d*(k+1)
    let C := (d+1)*(k+1)
    let size : Vec := fun _ => k+1
    (∀ i, i < n → 0 < size i) ∧
    total n size + q*C < (k+1)*C ∧
    (∃ a, Packs n k C size a ∧ items n a k = d) ∧
    ∀ a, Valid n k C size a → d ≤ items n a k := by
  intro k n C size
  let v : Vec := fun i => i % (k+1)
  have occ (j : Nat) (hj : j ≤ k) : items n v j = d :=
    round_robin d k j (by omega)
  have lt (j : Nat) (hj : j ≤ k) : load n size v j < C := by
    unfold size C
    rw [constant_load,occ _ hj, Nat.succ_mul d (k+1), Nat.mul_comm d]
    omega
  refine ⟨fun _ _ => Nat.succ_pos _, ?_, ?_, ?_⟩
  · unfold size n C
    rw [total_const]
    have eq : q*(d+1) = k := rfl
    have m := congrArg (fun z => z*(k+1)) eq
    change q*(d+1)*(k+1) = k*(k+1) at m
    grind
  · exact ⟨v,⟨⟨fun i _ => Nat.le_of_lt_succ (Nat.mod_lt i (Nat.succ_pos _)),
        fun j hj => lt j (by omega)⟩,lt k (Nat.le_refl _)⟩,occ k (Nat.le_refl _)⟩
  · intro a valid
    have each : ∀ j, j < k → items n a j ≤ d := by
      intro j hj
      have h := valid.2 j hj
      unfold size C at h
      rw [constant_load,Nat.mul_comm (d+1)] at h
      exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h)
    have upper : total k (items n a) ≤ total k (fun _ => d) := total_mono each
    rw [total_const] at upper
    have eq := conservation (fun _ => 1) a valid.1
    change total (k+1) (items n a) = _ at eq
    rw [total,total_const,Nat.mul_one] at eq
    have nval : n = k*d + d := by unfold n; rw [Nat.mul_succ, Nat.mul_comm d k]
    omega

end InferenceMath.Packing
#print axioms InferenceMath.Packing.repack
#print axioms InferenceMath.Packing.sharp_count
