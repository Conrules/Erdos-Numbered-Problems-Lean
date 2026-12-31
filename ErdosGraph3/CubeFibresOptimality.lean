import ErdosGraph3.CubeFibresMixing

/-!
# Optimizing the choice of triple fibres

The selected set need not avoid loops for the comparison.
A loop inside it adds one further unit to the correction
for ordered incidences. In particular a loop-free set of
minimum internal incidence count maximizes the number of
edges at fixed order.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U W : Type*} [Fintype U] {R : U → U → Prop} {S : Finset U}
  {π : U → W} {q d : ℕ} {x y : U}

omit [Fintype U] in
lemma fees_le [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x) :
    insideSum R S ≤ 2*(∑ i : S, ∑ j : S, toll R i j) := by
  have t (i j : S) : mark R i.val j.val ≤ toll R i j + toll R j i := by
    rcases le_total i j with e|e
    · exact le_trans (le_of_eq (show mark R i.val j.val = toll R i j by simp [toll,e]))
        (Nat.le_add_right ..)
    exact le_trans (le_of_eq (show mark R i.val j.val = toll R j i by
      rw [toll,if_pos e,mark_sym sym])) (Nat.le_add_left ..)
  have w := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => t i j
  simp only [sum_add_distrib] at w
  rw [sum_comm (f := fun i j : S => toll R j i)] at w
  rw [inside_sum,two_mul]
  exact w

theorem lift_le [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x)
    (reg : ∀ x, count R x = d) :
    2*(liftGraph S sym).edgeSet.ncard + 2*loops R + insideSum R S ≤
      4*Fintype.card U*d + 4*#S*d := by
  have g := parts (liftGraph S sym) (fun _ _ h => h.2.2)
  change 2*(liftGraph S sym).edgeSet.ncard =
    (∑ x, ∑ y, ordMark S sym x y) + 2*∑ i : S, ∑ x, extraMark sym i x at g
  have h := sum_congr (s₁ := univ) rfl fun i _ => extra_degree (S := S) sym i
  rw [sum_add_distrib,← Finset.mul_sum] at h
  have a := ordinary S sym
  simp only [reg,sum_const,smul_eq_mul,card_univ,Fintype.card_coe] at h a
  unfold loops
  linarith only [g,h,fees_le (S := S) sym,a]

theorem maximize {T : Finset U} [LinearOrder S] [LinearOrder T]
    (sym : ∀ ⦃x y⦄, R x y → R y x) (reg : ∀ x, count R x = d)
    (no : ∀ s ∈ S, ¬R s s) (sz : #T = #S) (low : insideSum R S ≤ insideSum R T) :
    (liftGraph T sym).edgeSet.ncard ≤ (liftGraph S sym).edgeSet.ncard := by
  have a := lift_count sym no
  rw [← inside_sum] at a
  simp only [reg,sum_const,smul_eq_mul,card_univ,Fintype.card_coe] at a
  have b := lift_le (S := T) sym reg
  rw [sz] at b
  unfold loops at b
  linarith only [a,b,low]

#print axioms fees_le
#print axioms lift_le
#print axioms maximize
end Bounds576
