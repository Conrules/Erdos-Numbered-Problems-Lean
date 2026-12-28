import ErdosGraph3.CubeParallel

/-!
# Removing one region without losing directional surplus

The potential is N times an unnormalized signed average minus
the mass of the remaining set. A bright region removes at least
1/N of the entire cube. When the double-edge overlap is at most
1/N³, removing it does not decrease the other direction's
potential. The region depends on the pivot and its short list.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {X D : Finset V → Prop} {N K : ℕ}
  {f : Rules V} {i j : V}

def surplus (N : ℕ) (X : Finset V → Prop) (f : Rules V) (i : V) :=
  (N : ℝ) * (uniform V).E (restricted X f i) - prob X

def keep (X D : Finset V → Prop) (x : Finset V) := X x ∧ ¬D x

def removedMass (X D : Finset V → Prop) :=
  (uniform V).E (fun x => ind (D x) * ind (X x))

theorem prob_nn (X : Finset V → Prop) : 0 ≤ prob X := (uniform V).nnE fun _ => ind_nn _

theorem prob_keep (X D : Finset V → Prop) : prob (keep X D) = prob X - removedMass X D := by
  unfold prob removedMass
  rw [← (uniform V).sub]
  apply (uniform V).congr
  intro x
  by_cases h : D x <;> simp [keep,ind,h]

theorem surplus_keep (N : ℕ) (X D : Finset V → Prop) (f : Rules V) (i : V) :
    surplus N (keep X D) f i = surplus N X f i + removedMass X D -
      N * (uniform V).E (fun x => ind (D x) * restricted X f i x) := by
  have a : (uniform V).E (restricted (keep X D) f i) = (uniform V).E (restricted X f i) -
      (uniform V).E (fun x => ind (D x) * restricted X f i x) := by
    rw [← (uniform V).sub]
    apply (uniform V).congr
    intro x
    by_cases h : D x <;> simp [restricted,keep,ind,h]
  rw [surplus,surplus,a,prob_keep]
  ring

variable [LinearOrder V] {L : Finset (Finset V)}

structure LowCross (N K : ℕ) (f : Rules V) (i j : V) (L : Finset (Finset V)) : Prop where
  closed : ClosedMasks L
  size : L.card ≤ K
  left : Avoids L i
  right : Avoids L j
  small : (N : ℝ)^3 * crossRate f i j L ≤ 1

def cutOut (N K : ℕ) (X : Finset V → Prop) (f : Rules V) (i : V)
    (L : Finset (Finset V)) :=
  bright N (trim N K (restricted X f i) L) (restricted X f i)

theorem LowCross.mass (a : LowCross N K f i j L)
    (k : 0 < K) (u : 4 ≤ surplus N X f i) :
    1 ≤ (N : ℝ) * removedMass X (cutOut N K X f i L) := by
  have b : 4 ≤ (N : ℝ) * (uniform V).E (restricted X f i) :=
    u.trans (sub_le_self _ (prob_nn _))
  refine (bright_mass k a.size a.closed b).trans (mul_le_mul_of_nonneg_left
    ((uniform V).mono ?_) (Nat.cast_nonneg _))
  exact fun _ => mul_le_mul_of_nonneg_left (restricted_le _ _ _ _) (ind_nn _)

theorem LowCross.cost (a : LowCross N K f i j L)
    (k : 0 < K) (p : FlatAt i X) (q : FlatAt j X) :
    (uniform V).E (fun x => ind (cutOut N K X f i L x) * restricted X f j x) ≤
    N * crossRate f i j L := by
  let D := cutOut N K X f i L
  have d : FlatAt i D := a.left.bright inter_subset_left N _
  have w (x : Finset V) : ind (D x) ≤ N * proj L (twin f i j) x := by
    by_cases t : D x
    · rw [ind,if_pos t]
      exact (bright_value k a.size t).trans (mul_le_mul_of_nonneg_left
        (projected_twin a.closed a.right q f i x) (Nat.cast_nonneg _))
    · rw [ind,if_neg t]
      exact mul_nonneg (Nat.cast_nonneg _) (projected_twin_nn a.closed _ _ _ _)
  have t := weighted_twin p f j (w := fun x => ind (D x))
    (fun _ => ind_nn _) (fun x => congrArg ind (propext (d x)))
  refine t.trans ?_
  rw [crossRate,← (uniform V).left]
  apply (uniform V).mono
  intro x
  rw [mul_comm (twin _ _ _ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (w x) (ind_nn _)

theorem LowCross.surplus (a : LowCross N K f i j L)
    (n : 0 < N) (k : 0 < K) (p : FlatAt i X) (q : FlatAt j X)
    (u : 4 ≤ Bounds86.surplus N X f i) :
    Bounds86.surplus N X f j ≤ Bounds86.surplus N (keep X (cutOut N K X f i L)) f j := by
  rw [surplus_keep]
  have z := mul_le_mul_of_nonneg_left (a.cost k p q) (sq_nonneg (N : ℝ))
  have t := a.mass k u
  have y := a.small
  have b : 0 < (N : ℝ) := by exact_mod_cast n
  apply (mul_le_mul_iff_right₀ b).mp
  linarith only [z,t,y]

#print axioms LowCross.mass
#print axioms LowCross.cost
#print axioms LowCross.surplus
end Bounds86
