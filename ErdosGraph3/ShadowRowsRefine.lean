import ErdosGraph3.ShadowRowsGap

/-!
# A binary refinement suffices

Make one split by the sign of the residual. Replacing
the shifted rows by their new means can only improve
the score.
-/

noncomputable section
namespace Bounds1178.Rows
open Finset SimpleGraph Bounds810 Bounds1178.Energy Filter
open scoped Classical

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {L : V → X} {A : Finset V} {W U : V → V → ℝ} {f g : V → ℝ}
  {h k n : ℕ} {δ ε b : ℝ}

variable [Fintype X]

theorem refine_once (L : V → X) (p : 0 < δ) (q : ¬Close G (rows G L) δ) :
    ∃ L' : V → X × Bool,
      fit G (rows G L) + δ^2*(order V)^2 ≤ fit G (rows G L') := by
  unfold Close at q
  push Not at q
  obtain ⟨g,a,e⟩ := q
  let W := rows G L
  let L' : V → X × Bool := fun x => (L x, decide (gap G W g x < 0))
  let C : X × Bool → V → ℝ := fun z y =>
    mean G (cell L z.1) y + (if z.2 then -δ else δ)*g y
  have w (x : V) : C (L' x) = shifted W g (direction (gap G W g x) δ) x := by
    ext y
    simp [C,L',shifted,direction,W,rows]
  have t := sum_le_sum (s := univ) fun x _ => gap_improve a G W δ x
  simp_rw [← w] at t
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at t
  refine ⟨L',le_trans ?_ (fit_best G L' C)⟩
  have u := mul_le_mul_of_nonneg_left e.le p.le
  change fit G W + _ ≤ _
  change δ * (δ*(order V)^2) ≤ δ * ∑ x, |gap G W g x| at u
  unfold fit order at *
  linarith only [t,u]

#print axioms refine_once
end Bounds1178.Rows
