import ErdosGraph3.StarPlaneLimit

/-!
# Transferring consecutive prime gaps to star Ramsey numbers

The exponent and the prime-gap hypothesis are kept explicit.
The first lemma locates consecutive primes bracketing any
sufficiently large real number.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

open Real Filter
open scoped Topology
variable {n N q m k d r : ℕ} {x y c ε : ℝ}

variable {p : ℕ} {α : ℝ}

def Consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ t : ℕ, p < t → t < q → ¬ t.Prime

def Gaps (α : ℝ) : Prop :=
  ∀ᶠ p : ℕ in atTop, ∀ q, Consecutive p q → (q:ℝ)-p ≤ (p:ℝ)^α

theorem bracket (hp : p.Prime) (a : (p:ℝ) ≤ x) :
    ∃ i j : ℕ, Consecutive i j ∧ p ≤ i ∧ (i:ℝ) ≤ x ∧ x < j := by
  let A := (range (⌊x⌋₊+1)).filter Nat.Prime
  have u : 0 ≤ x := (Nat.cast_nonneg p).trans a
  have v : p ∈ A := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_floor a)),hp⟩
  have h : A.Nonempty := ⟨p,v⟩
  let i := A.max' h
  obtain ⟨f,g⟩ := mem_filter.mp (A.max'_mem h)
  have l : i ≤ ⌊x⌋₊ := Nat.le_of_lt_succ (mem_range.mp f)
  have r : ∃ j : ℕ, ⌊x⌋₊ < j ∧ j.Prime := Nat.exists_infinite_primes (⌊x⌋₊+1)
  obtain ⟨b,c⟩ := Nat.find_spec r
  refine ⟨i,Nat.find r,⟨g,c,l.trans_lt b,?_⟩,A.le_max' _ v,(Nat.le_floor_iff u).mp l,
    (Nat.floor_lt u).mp b⟩
  intro t w y z
  rcases le_or_gt t ⌊x⌋₊ with e|e
  · exact w.not_ge (A.le_max' _ (mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le e),z⟩))
  exact y.not_ge (Nat.find_min' r ⟨e,z⟩)

theorem interval (u : 0 ≤ α) (h : Gaps α) :
    ∀ᶠ x : ℝ in atTop, ∃ q : ℕ, IsPrimePow q ∧ x < q ∧ (q:ℝ) ≤ x + x^α := by
  obtain ⟨k,v⟩ := eventually_atTop.1 h
  obtain ⟨p,a,b⟩ := Nat.exists_infinite_primes k
  filter_upwards [eventually_ge_atTop (p:ℝ)] with x i
  obtain ⟨l,q,f,g,j,r⟩ := bracket b i
  refine ⟨q,(isPrimePow_nat_iff q).mpr ⟨q,1,f.2.1,by decide,pow_one q⟩,r,?_⟩
  linarith only [v l (a.trans g) q f,j,Real.rpow_le_rpow (by positivity) j u]
#print axioms bracket
#print axioms interval
end Bounds552.Plane
