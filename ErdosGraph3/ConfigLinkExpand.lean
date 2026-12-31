import ErdosGraph3.ConfigLinkFaces

/-!
# Expansion below a binomial threshold

Use the iterated Kruskal–Katona inequality to move the problem
to the first r+u points. Every r-uniform family with at most
binom(r+u,r) members has at least as many u-faces as edges.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


open scoped FinsetFamily

lemma shadow_identity {A : Finset (Finset (Fin n))} (a : Uniform A r) (b : u ≤ r) :
    ∂^[r-u] A = faces A u := by
  ext f
  rw [mem_shadow_iterate_iff_exists_mem_card_add,mem_faces]
  constructor
  · rintro ⟨e,m,i,h⟩
    rw [a m] at h
    exact ⟨e,m,i,by omega⟩
  · rintro ⟨e,m,i,h⟩
    exact ⟨e,m,i,by rw [a m,h]; omega⟩

theorem expansion {A : Finset (Finset (Fin n))} (a : Uniform A r) (b : u ≤ r)
    (q : #A ≤ (r+u).choose r) : #A ≤ #(faces A u) := by
  by_cases i : r+u < n
  · obtain ⟨D,C,h,p,m,z⟩ := on_first i q
    have w := iterated_kk (𝒜 := A) (r := r) (k := r-u) (fun _ j => a j) m.le z
    rw [shadow_identity (fun _ j => (mem_powersetCard.mp (p j)).2 : Uniform C r) b,
      shadow_identity a b] at w
    exact m.ge.trans ((small_ground b h.le p).trans w)
  · apply small_ground b (D := univ)
    · simpa only [card_univ,Fintype.card_fin] using le_of_not_gt i
    · exact fun _ j => mem_powersetCard.mpr ⟨subset_univ _,a j⟩

#print axioms shadow_identity
#print axioms expansion
end Bounds1157.Links
