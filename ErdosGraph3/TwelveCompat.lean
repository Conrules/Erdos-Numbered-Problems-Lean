import ErdosGraph3.TwelveTree1
import ErdosGraph3.TwelveTree2

/-!
# One-sided compatibility of an extra permutation

Unlike a test using both orientations, the array here always
has four rows and three columns, with the extra permutation
in the first row. Either it enables a rainbow array in this
orientation alone, or it is a row of the specified square.
-/

namespace Bounds811.Twelve

theorem Found.pull {π : I → I} (A : Change)
    (h : Found (A.t ∘ π ∘ A.p.symm)) : Found π := by
  obtain ⟨u,v,hg⟩ := h
  have he := hg.map A.flip
  refine ⟨A.p.symm ∘ u,A.p.symm ∘ v,?_⟩
  have e : A.flip.t ∘ ((A.t ∘ π ∘ A.p.symm) ∘ v) = π ∘ (A.p.symm ∘ v) := by
    funext i
    simp [Function.comp,Change.flip]
  rw [e] at he
  exact he

theorem Found.of_wrong {π : I → I} (hp : Function.Injective π) {a b : I}
    (ha : π a = 11) (hb : π b ≠ L a b) : Found π := by
  have ne : a ≠ b := by rintro rfl; exact hb (ha.trans (diag a).symm)
  obtain ⟨A,he,hf,hg⟩ := Change.normalize ne hb
  apply Found.pull A
  let σ := A.t ∘ π ∘ A.p.symm
  have hi : Function.Injective σ := A.t.injective.comp (hp.comp A.p.symm.injective)
  have h₁ : σ 11 = 11 := by
    change A.t (π (A.p.symm 11)) = 11
    rw [← he,A.p.symm_apply_apply,ha,A.fix,he]
  have h₂ : σ 0 = A.t (π b) := by
    change A.t (π (A.p.symm 0)) = _
    rw [← hf,A.p.symm_apply_apply]
  rcases hg with h|h|h
  · exact (ne (hp (ha.trans (A.t.injective (A.fix.trans h.symm))))).elim
  · exact found1 hi h₁ (h₂.trans h)
  · exact found2 hi h₁ (h₂.trans h)

theorem compatible {π : I → I} (hp : Function.Injective π) (no : ¬ Found π) :
    ∃ i, π = L i := by
  obtain ⟨a,ha⟩ := (Finite.injective_iff_bijective.mp hp).2 11
  refine ⟨a,funext fun b => ?_⟩
  by_contra h
  exact no (Found.of_wrong hp ha h)

#print axioms compatible
end Bounds811.Twelve
