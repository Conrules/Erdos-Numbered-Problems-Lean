import ErdosGraph3.CubeFibresOptimality
import ErdosGraph3.CubeFibresBand

/-!
# Exact optimality of the selected band

The choice of levels attains equality in the mixing bound.
For this base it gives at least as many edges as any selection
of the same size in the specified lift, including selections
containing base loops. This asserts optimality only within
the replacement construction.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] {a b : Space F} {T : Finset F}

theorem band_equality (ns : ¬ IsSquare (-1:F)) (rep : ∀ t : F, ∃ a b, a^2+b^2 = t)
    (cl : ∀ t ∈ T, -t ∈ T) :
    (Fintype.card F+1)*#(band T)^2 =
      (Fintype.card F)^4*#(band T) + (Fintype.card F)^3*insideSum incident (band T) := by
  have e := sum_congr (s₁ := univ) rfl fun i _ => selected ns rep cl i
  rw [sum_add_distrib,← inside_sum,sum_const,sum_const] at e
  simp only [smul_eq_mul,card_univ,Fintype.card_coe,band_order] at e
  rw [band_order]
  linarith only [congrArg (fun k => (Fintype.card F)^3*k) e]

lemma base_mixing (two : (2:F) ≠ 0) (nt : ¬ IsSquare (2:F)) (S : Finset (Space F)) :
    (Fintype.card F+1)*#S^2 ≤
      (Fintype.card F)^4*#S + (Fintype.card F)^3*insideSum incident S := by
  have b : Fintype.card (F × F) = (Fintype.card F)^2 := by rw [Fintype.card_prod,sq]
  have v : Separates (incident (F := F)) Prod.fst :=
    fun _ _ _ p q => fix_first p q
  exact mixing Fintype.card_pos (order F) b (thin nt two) regular v S

theorem band_min (two : (2:F) ≠ 0) (nt : ¬ IsSquare (2:F))
    (ns : ¬ IsSquare (-1:F)) (rep : ∀ t : F, ∃ a b, a^2+b^2 = t)
    (cl : ∀ t ∈ T, -t ∈ T) {S : Finset (Space F)} (sz : #S = #(band T)) :
    insideSum incident (band T) ≤ insideSum incident S := by
  have h := base_mixing two nt S
  rw [sz,band_equality ns rep cl] at h
  exact le_of_mul_le_mul_left (Nat.le_of_add_le_add_left h) (by positivity)

theorem band_best (two : (2:F) ≠ 0) (nt : ¬ IsSquare (2:F))
    (ns : ¬ IsSquare (-1:F)) (rep : ∀ t : F, ∃ a b, a^2+b^2 = t)
    (cl : ∀ t ∈ T, -t ∈ T) (z : 0 ∉ T)
    {S : Finset (Space F)} [LinearOrder S] [LinearOrder (band T)] (sz : #S = #(band T)) :
    (liftGraph S mirror).edgeSet.ncard ≤ (liftGraph (band T) mirror).edgeSet.ncard :=
  maximize mirror regular (no_loop two z) sz (band_min two nt ns rep cl sz)

#print axioms band_equality
#print axioms base_mixing
#print axioms band_min
#print axioms band_best
end Bounds576
