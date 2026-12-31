import ErdosGraph3.ConfigPartiteProjection

/-!
# A complete partite box descends through the projection

Two points in distinct classes occur in a common lifted edge.
Two in the same class already have the same first coordinate.
In both cases distinct points have distinct projections.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

lemma point {W : Type} (ι : Fin r × Fin q ↪ W) (z : Fin r → Fin q)
    (i : Fin r) (a : Fin q) (h : z i = a) :
    ι (i,a) ∈ transversal ι z := mem_image.mpr ⟨i,mem_univ _,by rw [h]⟩

lemma mapped {W : Type} (ι : Fin r × Fin q ↪ W) (z : Fin r → Fin q) (f : W → V) :
    (transversal ι z).image f = univ.image (fun i => f (ι (i,z i))) := by
  rw [transversal,image_image]
  rfl

variable [Fintype V]

lemma descend (u : Uniform H r)
    (ι : Fin r × Fin q ↪ Fin r × V) (b : ∀ i j, (ι (i,j)).1 = i)
    (h : ∀ z, transversal ι z ∈ copied H r) : ContainsBox H r q := by
  let f := Prod.snd ∘ ι
  have t : Function.Injective f := by
    rintro ⟨i,a⟩ ⟨j,d⟩ e
    apply ι.injective
    by_cases w : i = j
    · exact Prod.ext ((b i a).trans (w.trans (b j d).symm)) e
    let z := fun l => if l = i then a else d
    apply projected_inj u (h z) _ _ e
    · exact point ι z i a (by simp [z])
    · exact point ι z j d (by simp [z,Ne.symm w])
  refine ⟨⟨f,t⟩,fun z => ?_⟩
  have i := projected (h z)
  rw [mapped] at i
  exact i

theorem copy_free (p : 0 < r) (w : 0 < v/r) (u : Uniform H r)
    (z : ¬ContainsBox H r (v/r)) : ¬Contains (copied H r) v (volume r v) := by
  intro b
  rw [← copied_all H r] at b
  obtain ⟨ι,y,k⟩ := labelled p w (copied_uniform H r) b
  exact z (descend u ι y k)

#print axioms descend
#print axioms copy_free
end Bounds1157.Partite
