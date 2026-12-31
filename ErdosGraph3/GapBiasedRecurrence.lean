import ErdosGraph3.GapBiasedFail
import ErdosGraph3.GapBiasedExtend

/-!
# Weighted recurrence for the two types of failure

Compare all extensions with the surviving ones and sum
the reconstruction costs only over constraints incident
with the new variable.
-/

noncomputable section
namespace RamseyGaps.Biased
open Finset Real RamseyGaps.Local
open scoped Classical

variable {V : Type} {F H C D : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b c d r s : ℕ} {a w z : ℝ}

theorem weighted (F H : Finset (Finset V)) (a : 0 ≤ w) (e : x ∈ S) :
    (w+1)*value F H w (S.erase x) ≤ value F H w S +
      (∑ B ∈ active F S x, value F H w (S \ B)) +
      (∑ B ∈ active H S x, w^#B * value F H w (S \ B)) := by
  let R := (active F S x).biUnion (red_fill F H S)
  let U := (active H S x).biUnion (blue_fill F H S)
  have h : extend F H (S.erase x) x ⊆ valid F H S ∪ R ∪ U := by
    intro T i
    by_cases r : safe F T
    · by_cases b : safe H (S \ T)
      · exact mem_union_left _ (mem_union_left _
          (mem_valid.mpr ⟨(from_extension e i).1,r,b⟩))
      exact mem_union_right _ (blue_fail e i b)
    exact mem_union_left _ (mem_union_right _ (red_fail e i r))
  rw [←extension_sum F H w e]
  refine (mono a _ h).trans ((join a S _ _).trans (add_le_add
    ((join a S _ _).trans (add_le_add le_rfl ?_)) ?_))
  · exact (cover a S _ _).trans (sum_le_sum fun _ i =>
      red_bound F H a (active_mem i).2.2)
  exact (cover a S _ _).trans (sum_le_sum fun _ i =>
    (blue_sum F H w (active_mem i).2.2).le)
#print axioms weighted
end RamseyGaps.Biased
