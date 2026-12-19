import Std

/- Numerical layer of the proof. I indexes prefix boundaries. All minima
   are witnessed. The mapping from a trace to these integer counts and the
   combinatorial interpretation of sorted swaps are separate arguments. -/
namespace Prefix
variable {I : Type}

def Minimum (f : I → Nat) (v : Nat) : Prop :=
  (∀ i, v ≤ f i) ∧ ∃ i, f i = v

/-- Splitting the capacity-limited term creates the empty prefix. -/
theorem splitCap (b p : I → Nat) (C u v : Nat)
    (hb : Minimum b u) (hp : Minimum (fun i => b i + p i) v) :
    Minimum (fun i => b i + min C (p i)) (min (C + u) v) := by
  simp only [Minimum] at *
  rcases hb with ⟨hb, i, hi⟩
  rcases hp with ⟨hp, j, hj⟩
  constructor
  · intro k
    have h := hb k
    have g := hp k
    omega
  · by_cases h : C + u ≤ v
    · exact ⟨i, by have g := hp i; omega⟩
    · exact ⟨j, by have g := hb j; omega⟩

/-- Any retained subset is bounded by simultaneous saturation. -/
theorem dominated (b p s : I → Nat) (C v w : Nat)
    (h : ∀ i, s i ≤ p i ∧ s i ≤ C)
    (hs : Minimum (fun i => b i + s i) v)
    (hp : Minimum (fun i => b i + min C (p i)) w) : v ≤ w := by
  simp only [Minimum] at *
  obtain ⟨i, hi⟩ := hp.2
  have g := hs.1 i
  have e := h i
  omega

/-- Joint loss is a maximum prefix deficit. Natural subtraction is truncated. -/
theorem loss (b p s : I → Nat) (v r : Nat)
    (hp : Minimum (fun i => b i + p i) (v+r))
    (hs : Minimum (fun i => b i + s i) v) :
    (∀ i, (p i - s i) - (b i + p i - (v+r)) ≤ r) ∧
    ∃ i, (p i - s i) - (b i + p i - (v+r)) = r := by
  simp only [Minimum] at *
  constructor
  · intro i
    have h := hs.1 i
    have g := hp.1 i
    omega
  · obtain ⟨i,hi⟩ := hs.2
    have g := hp.1 i
    exact ⟨i, by omega⟩

theorem oneDrop (before after d : I → Nat) (v w : Nat)
    (h : ∀ i, after i + d i = before i ∧ d i ≤ 1)
    (hp : Minimum before v) (hs : Minimum after w) :
    (w + 1 = v ↔ ∃ i, before i = v ∧ d i = 1) := by
  simp only [Minimum] at *
  constructor
  · intro hr
    obtain ⟨i, hi⟩ := hs.2
    have e := h i
    have g := hp.1 i
    exact ⟨i, by omega⟩
  · rintro ⟨i, hi, di⟩
    obtain ⟨j,hj⟩ := hs.2
    have a := h i
    have b := h j
    have c := hp.1 j
    have f := hs.1 i
    omega

/-- A strict dominator cannot be defeated by nondecreasing increments. -/
theorem prune {a b x y : Nat} (h : a < b) (g : x ≤ y) : a+x < b+y := by
  omega

/-- The indicators for a removed item and an added item are nested.
    A gain of one occurs exactly when every tight prefix gains. -/
theorem oneSwap (f g inc dec : I → Nat) (v w : Nat)
    (hs : Minimum f v) (ht : Minimum g w)
    (h : ∀ i, g i + dec i = f i + inc i ∧ inc i ≤ 1 ∧ dec i ≤ 1)
    (nested : ∀ i j, (inc i ≤ inc j ∧ dec i ≤ dec j) ∨
                        (inc j ≤ inc i ∧ dec j ≤ dec i)) :
    (w = v+1 ↔ ∀ i, f i = v → inc i = 1 ∧ dec i = 0) := by
  simp only [Minimum] at *
  constructor
  · intro hw i hi
    have a := h i
    have b := ht.1 i
    omega
  · intro gain
    obtain ⟨i, hi⟩ := hs.2
    obtain ⟨j, hj⟩ := ht.2
    have a := h i
    have b := h j
    have c := gain i hi
    have d := ht.1 i
    have e := hs.1 j
    have x := nested i j
    by_cases eq : f j = v
    · have y := gain j eq
      omega
    · omega

/-- Prefix count after adding the k earliest unselected items and dropping
    the k latest selected ones. S has size C, P = S disjoint union D. -/
def repaired (s d C k : Nat) : Nat := s + min k d - (k - (C - s))

theorem repairExact (b s d : I → Nat) (C v r k : Nat)
    (hk : k ≤ r)
    (hs : Minimum (fun i => b i + s i) v)
    (hp : Minimum (fun i => b i + s i + d i) (v+r))
    (bound : ∀ i, s i ≤ C ∧ v+r ≤ b i+C)
    (nested : ∀ i j, s i ≤ s j ∨ d j ≤ d i) :
    Minimum (fun i => b i + repaired (s i) (d i) C k) (v+k) := by
  simp only [Minimum] at *
  obtain ⟨j,hj⟩ := hs.2
  have a := hp.1 j
  have c := bound j
  constructor
  · intro i
    have x := hs.1 i
    have y := hp.1 i
    have z := bound i
    have q := nested i j
    unfold repaired
    omega
  · refine ⟨j, ?_⟩
    unfold repaired
    omega

theorem repairUpper (b s d q : I → Nat) (v r w budget : Nat)
    (hs : Minimum (fun i => b i + s i) v)
    (hp : Minimum (fun i => b i + s i + d i) (v+r))
    (hq : Minimum (fun i => b i + q i) w)
    (h : ∀ i, q i ≤ s i + budget ∧ q i ≤ s i + d i) :
    w ≤ v + min budget r := by
  simp only [Minimum] at *
  obtain ⟨i,hi⟩ := hs.2
  obtain ⟨j,hj⟩ := hp.2
  have a := h i
  have c := h j
  have x := hq.1 i
  have y := hq.1 j
  omega
end Prefix
