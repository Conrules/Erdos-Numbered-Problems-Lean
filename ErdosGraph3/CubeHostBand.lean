import ErdosGraph3.CubeHostExact
import ErdosGraph3.CubeFibresBandBest

/-!
# Changing the selection as well as the graph

The only possible gain over a symmetric band of the
same size comes from selecting more loops. A symmetric
band containing level zero selects all loops, so the bound
is then attained even when both choices vary.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {F V : Type*} [Field F] [Fintype F] {T : Finset F}
  {S : Finset (Space F)} [Fintype V] {G : SimpleGraph V} {f : V → Space F}

lemma all_loops (two : (2:F) ≠ 0) (z : 0 ∈ T) :
    selectedLoops incident (band T) = loops (incident (F := F)) := by
  unfold selectedLoops loops
  apply sum_subset (subset_univ _)
  intro x _ h
  unfold mark
  apply if_neg
  intro r
  have e : x.2.2 = 0 := congrArg Prod.snd ((Bounds576.diagonal two).mp r)
  exact h (mem_band.mpr (e.symm ▸ z))

theorem compare_band (two : (2:F) ≠ 0) (nt : ¬ IsSquare (2:F))
    (ns : ¬ IsSquare (-1:F)) (rep : ∀ t : F, ∃ a b, a^2+b^2 = t)
    (cl : ∀ t ∈ T, -t ∈ T) [LinearOrder (band T)]
    (sz : #S = #(band T)) (H : Supported G f S incident) (no : ¬Q3 ⊑ G) :
    2*G.edgeSet.ncard + selectedLoops incident (band T) ≤
      2*(filled (band T) mirror).edgeSet.ncard + selectedLoops incident S := by
  have k : 4 ≤ (Fintype.card F)^2 :=
    Nat.pow_le_pow_left (show 2 ≤ Fintype.card F from Fintype.one_lt_card) 2
  have a := regular_bound k regular mirror H no
  have b := exact_size (band T) mirror
  simp only [regular,sum_const,card_univ,smul_eq_mul] at b
  rw [sz] at a
  linarith only [a,b,bill_eq incident (band T),band_min two nt ns rep cl sz]

theorem band_optimal (two : (2:F) ≠ 0) (nt : ¬ IsSquare (2:F))
    (ns : ¬ IsSquare (-1:F)) (rep : ∀ t : F, ∃ a b, a^2+b^2 = t)
    (cl : ∀ t ∈ T, -t ∈ T) (z : 0 ∈ T) [LinearOrder (band T)]
    (sz : #S = #(band T)) (H : Supported G f S incident) (no : ¬Q3 ⊑ G) :
    G.edgeSet.ncard ≤ (filled (band T) mirror).edgeSet.ncard := by
  have a := compare_band two nt ns rep cl sz H no
  rw [all_loops two z] at a
  have k := selected_le incident S
  omega

#print axioms all_loops
#print axioms compare_band
#print axioms band_optimal
end Bounds576.Host
