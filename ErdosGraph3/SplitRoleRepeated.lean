import ErdosGraph3.SplitRoleMoment
import ErdosGraph3.SplitRoleEvents

/-!
# Independent copies preserve a strict comparison

The pretended multiplication of a score at a point can be replaced
by independent copies if one imposes the test on every copy. A
weighted restriction of positive mass must survive this operation.
This calculation applies to each factorization successively.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]
  {k : ℕ} {p : X → ℝ} {g : X → Y → ℝ} {P : X → Y → Prop}

def batch (D : Type*) [Fintype D] (v : X → Y → ℝ) (x : X) (u : D → Y) : ℝ :=
  (∑ i, v x (u i)) / Fintype.card D

omit [Fintype X] [Fintype Y] in
theorem batch_lt [Nonempty D] {v : X → Y → ℝ} {L : ℝ} {x : X} {u : D → Y}
    (h : ∀ i, v x (u i) < L) : batch D v x u < L := by
  rw [batch,div_lt_iff₀ (by exact_mod_cast Fintype.card_pos (α := D)),mul_comm]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i))

theorem base_mono (pn : ∀ x, 0 ≤ p x) (gn : ∀ x y, 0 ≤ g x y)
    {Q : X → Y → Prop} (h : ∀ x y, P x y → Q x y) :
    baseMass p g P ≤ baseMass p g Q := by
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (event_mono (gn x) (h x)) (pn x)

theorem repeat_score (D : Type*) [Fintype D] [Nonempty D] (pn : ∀ x, 0 ≤ p x)
    (pm : ∑ x, p x ≤ 2) (gn : ∀ x y, 0 ≤ g x y) (P : X → Y → Prop)
    (v : X → Y → ℝ) (L : ℝ) :
    2*(baseMass p g (fun x y => P x y ∧ v x y < L) / 2)^Fintype.card D ≤
      baseMass p (copies D g) (fun x u => every D P x u ∧ batch D v x u < L) := by
  refine (duplicate D pn pm gn _).trans (base_mono pn ?_ ?_)
  · exact fun x u => prod_nonneg (fun i _ => gn x (u i))
  · intro x u h
    exact ⟨fun i => (h i).1,batch_lt (fun i => (h i).2)⟩

/-- Exact inputs and outputs of any finite sequence of duplications.
The score at each step may be reindexed to expose a new variable. -/
inductive Chain (L : ℝ) : ℕ → ℝ → ℝ → Prop
  | refl (z : ℝ) : Chain L 1 z z
  | step {X Y D : Type} [Fintype X] [Fintype Y] [Fintype D] [Nonempty D]
      {m : ℕ} {z : ℝ} {p : X → ℝ} {g : X → Y → ℝ}
      {P : X → Y → Prop} {v : X → Y → ℝ}
      (pn : ∀ x, 0 ≤ p x) (pm : ∑ x, p x ≤ 2) (gn : ∀ x y, 0 ≤ g x y)
      (rest : Chain L m
        (baseMass p (copies D g) (fun x u => every D P x u ∧ batch D v x u < L)) z) :
      Chain L (Fintype.card D * m) (baseMass p g (fun x y => P x y ∧ v x y < L)) z

theorem Chain.propagate {L x y r : ℝ} (h : Chain L k x y) (hr : 0 ≤ r)
    (hx : 2*r ≤ x) : 2*r^k ≤ y := by
  induction h generalizing r with
  | refl => simpa using hx
  | @step X Y D _ _ _ _ m z p g P v pn pm gn rest ih =>
    rw [pow_mul]
    apply ih (pow_nonneg hr _)
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr (show r ≤ baseMass p g (fun x y => P x y ∧ v x y < L)/2
        by linarith only [hx]) _) zero_le_two).trans (repeat_score D pn pm gn P v L)

#print axioms repeat_score
#print axioms Chain.propagate
end Bounds562.Role
