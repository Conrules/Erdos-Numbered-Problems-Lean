import ErdosGraph3.TriangleUniversalConditions

/-!
# The gain of four is attainable

A finite kernel check provides an independent set of old
labels for every independent subset of the eight vertices.
Thus the four-cycle construction attains the upper bound
for the full class of universal rules.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace

local instance decP (P : Finset Eight) (I : Finset Four) : Decidable (testP P I) := by
  unfold testP stable
  infer_instance

local instance decEx (P : Finset Eight) : Decidable (∃ I ∈ options, testP P I) := by
  infer_instance

lemma project8 : ∀ P : Finset Eight, stable wagner P → ∃ I ∈ options, testP P I := by
  decide +kernel

theorem davis : Rule cycle4 univ wagner univ attach := by
  refine ⟨small4,small8,fun _ _ => subset_univ _,?_,?_,?_⟩
  · intro A t
    exact (stable_iff _ _).mp (independent8 A ((stable_iff _ _).mpr t.ind))
  · intro A B _ _ d
    exact disjoint_left.mpr (fun y j => separated8 _ _ (fun _ i => disjoint_left.mp d i) y j)
  intro P _ c
  obtain ⟨I,_,a,b,z⟩ := project8 P ((stable_iff _ _).mpr c)
  refine ⟨I,subset_univ _,(stable_iff _ _).mp a,b,?_⟩
  intro x i A l j
  exact z x i A j ((stable_iff _ _).mpr l.ind)

theorem sharp : Universal cycle4 univ wagner univ attach ∧
    #(univ : Finset Eight) = #(univ : Finset Four) + 4 :=
  ⟨davis.universal,by simp [Four,Eight]⟩

#print axioms project8
#print axioms davis
#print axioms sharp
end Bounds544.Interface
