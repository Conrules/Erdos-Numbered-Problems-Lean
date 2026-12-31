import ErdosGraph3.ConfigPartiteClasses
import Mathlib.Data.Fintype.Perm

/-!
# Counting colourings at one edge

Choose a bijection from the edge to all r colours and
colour its complement arbitrarily. These choices inject
into the colourings retaining the edge.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

abbrev Choices (e : Finset V) (r : ℕ) :=
  (↥e ≃ Fin r) × ({x : V // x ∉ e} → Fin r)

def colour (e : Finset V) (r : ℕ) (a : Choices e r) (x : V) : Fin r :=
  if m : x ∈ e then a.1 ⟨x,m⟩ else a.2 ⟨x,m⟩

theorem injective (e : Finset V) (r : ℕ) : Function.Injective (colour e r) := by
  intro a b w
  apply Prod.ext
  · apply Equiv.ext
    intro x
    simpa only [colour,dif_pos x.property] using congrFun w x.val
  · funext x
    simpa only [colour,dif_neg x.property] using congrFun w x.val

lemma reaches (a : Choices e r) : hits (colour e r a) e := by
  intro i
  let x := a.1.symm i
  exact ⟨x.val,x.property,by rw [colour,dif_pos x.property]; exact a.1.apply_symm_apply i⟩

variable [Fintype V]

theorem count (h : #e = r) :
    r.factorial * r^(Fintype.card V-r) ≤ #(univ.filter (fun χ : V → Fin r => hits χ e)) := by
  have b : (univ.image (colour e r)) ⊆ univ.filter (fun χ => hits χ e) := by
    intro χ m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_univ _,reaches a⟩
  have l := card_le_card b
  have g := Fintype.equivFinOfCardEq (show Fintype.card ↥e = r by simpa using h)
  rw [card_image_of_injective _ (injective e r),card_univ,Fintype.card_prod,
    Fintype.card_equiv g,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_subtype_compl (fun x => x ∈ e)] at l
  simpa [h] using l

#print axioms injective
#print axioms reaches
#print axioms count
end Bounds1157.Partite
