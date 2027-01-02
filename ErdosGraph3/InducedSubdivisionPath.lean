import ErdosGraph3.InducedAssemblyBridge

/-!
# Paths in a subdivision

We use an ambient vertex type independent of the path lengths.
The finite vertex set will use exactly the inner indices 1 through span−1.
-/

noncomputable section
namespace Bounds614.Subdivision
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (edges edge_rep edge_subset star_card pair_mem to_pair)
open Sum (inl inr)
open Assembly (Supported Exterior Witness)
variable {B E : Type} {A : Finset B} {P Q : Finset E}
  {S T Y : Finset (B ⊕ E × ℕ)} {e f : E} {x y z : B}
  {k n m d p q r t i j : ℕ}

/-- Each member of E denotes a path with two distinct ends in B.
Parallel paths are permitted. The span counts edges. -/
structure Network (B E : Type) where
  src : E → B
  dst : E → B
  span : E → ℕ
  proper : ∀ e, src e ≠ dst e
  large : ∀ e, 2 ≤ span e

variable (D : Network B E)

def point (e : E) (i : ℕ) : B ⊕ E × ℕ :=
  if i = 0 then inl (D.src e)
  else if i = D.span e then inl (D.dst e)
  else inr (e,i)

def arc (e : E) (i : ℕ) : Finset (B ⊕ E × ℕ) :=
  {point D e i, point D e (i+1)}

@[simp] lemma start (e : E) : point D e 0 = inl (D.src e) := by simp [point]

@[simp] lemma finish (e : E) : point D e (D.span e) = inl (D.dst e) := by
  have := D.large e
  simp [point,show D.span e ≠ 0 by omega]

lemma inside (l : 0 < i) (h : i < D.span e) : point D e i = inr (e,i) := by
  simp [point,l.ne',h.ne]

lemma coord (v : point D f j = inr (e,i)) : f = e ∧ j = i := by
  unfold point at v
  split_ifs at v
  simp_all

lemma distinct (e : E) : Function.Injective (point D e) := by
  intro i j h
  have a := D.proper e
  unfold point at h
  split_ifs at h <;> simp_all [Ne.symm a]

lemma step (e : E) (i : ℕ) : point D e i ≠ point D e (i+1) :=
  fun h => Nat.ne_of_lt (Nat.lt_succ_self i) (distinct D e h)

#print axioms inside
#print axioms coord
#print axioms distinct
#print axioms step
end Bounds614.Subdivision
