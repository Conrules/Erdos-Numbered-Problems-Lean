import ErdosGraph3.CubeFibresExtra

/-!
# An exact edge formula for the mixed lift

The formula works for a symmetric relation with loops.
The set of triple fibres must avoid the loops, which are
counted separately on the base.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U : Type*} {S : Finset U} {R : U → U → Prop}

variable [Fintype U] [LinearOrder S]
  {sym : ∀ ⦃x y⦄, R x y → R y x}

theorem lift_count (sym : ∀ ⦃x y⦄, R x y → R y x) (no : ∀ s ∈ S, ¬R s s) :
    2*(liftGraph S sym).edgeSet.ncard + 2*(∑ x, mark R x x) +
      (∑ i : S, ∑ j : S, mark R i.val j.val) =
      4*(∑ x, count R x) + 4*∑ i : S, count R i.val := by
  have g := parts (liftGraph S sym) (fun _ _ h => h.2.2)
  change 2*(liftGraph S sym).edgeSet.ncard =
    (∑ x, ∑ y, ordMark S sym x y) + 2*∑ i : S, ∑ x, extraMark sym i x at g
  have h := sum_congr (s₁ := univ) rfl fun i _ => extra_degree (S := S) sym i
  rw [sum_add_distrib,← Finset.mul_sum] at h
  linarith only [g,h,fees sym no,ordinary S sym]

def loops (R : U → U → Prop) := ∑ x, mark R x x

omit [LinearOrder S] in
theorem lift_lower {d k : ℕ} (sym : ∀ ⦃x y⦄, R x y → R y x)
    (thin : Thin R) (no : ∀ s ∈ S, ¬R s s)
    (reg : ∀ x, count R x = d) (ind : ∀ i : S, ∑ j : S, mark R i.val j.val = k) :
    4*Fintype.card U*d + 4*#S*d ≤
      2*extremalNumber (2*Fintype.card U + #S) Q3 + 2*loops R + #S*k := by
  let _ : LinearOrder S := linearOrderOfSTO WellOrderingRel
  have b := card_edgeFinset_le_extremalNumber
    (show Q3.Free (liftGraph S sym) from cube_free S sym thin)
  have v : Fintype.card (Point S) = 2*Fintype.card U + #S := by
    unfold Point
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,mul_comm]
  rw [← Set.ncard_coe_finset,coe_edgeFinset,v] at b
  have t := lift_count sym no
  simp only [reg,ind,sum_const,smul_eq_mul,card_univ,Fintype.card_coe] at t
  unfold loops
  linarith only [t,b]

#print axioms lift_count
#print axioms lift_lower
end Bounds576
