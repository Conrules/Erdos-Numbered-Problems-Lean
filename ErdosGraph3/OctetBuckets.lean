import ErdosGraph3.OctetLabels
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting copies by replacing columns independently

Each rejected label of weight t has a witness with all four
weights at least t. Choosing among columns with each of those
labels gives at least t⁴ distinct copies. All copies counted for
one label contain exactly that rejected label.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} {a b : V → I} {U Z : Finset V}
variable {e : Label} {A R : Finset Label} {t : ℕ}

def fiber (a b : V → I) (U : Finset V) (e : Label) :=
  U.filter fun z => label a b z = e

def wt (a b : V → I) (U : Finset V) (e : Label) := #(fiber a b U e)

def classOf (a b : V → I) (U : Finset V) (E : Finset Label) :=
  (copies a b U).filter fun Z => pattern a b Z = E

theorem class_lower (hz : Z ∈ copies a b U)
    (hw : ∀ f ∈ pattern a b Z, t ≤ wt a b U f) :
    t^4 ≤ #(classOf a b U (pattern a b Z)) := by
  obtain ⟨_,sz,bij⟩ := mem_copies.mp hz
  have choose_col (z : Z) : ∃ f : Fin t ↪ V,
      ∀ i, f i ∈ U ∧ label a b (f i) = label a b z := by
    have hc := hw _ (mem_image_of_mem (label a b) z.property)
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin t) ≤ Fintype.card (fiber a b U (label a b z))
        by simpa [wt] using hc)
    exact ⟨f.trans (Function.Embedding.subtype _),fun i => mem_filter.mp (f i).property⟩
  choose f hf using choose_col
  have sep (z w : Z) (i j : Fin t) (h : f z i = f w j) : z = w := by
    apply Subtype.ext
    apply bij.labels z.property w.property
    rw [← (hf z i).2,h,(hf w j).2]
  let S := fun g : Z → Fin t => univ.image fun z => f z (g z)
  have maps (g : Z → Fin t) : S g ∈ classOf a b U (pattern a b Z) := by
    have inj : Function.Injective (fun z => f z (g z)) := fun z w => sep z w _ _
    have size : #(S g) = 4 := by
      simp only [S,card_image_of_injective _ inj,card_univ,Fintype.card_coe,sz]
    have eq : pattern a b (S g) = pattern a b Z := by
      ext p
      constructor
      · intro hp
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
        obtain ⟨z,_,rfl⟩ := mem_image.mp hx
        exact mem_image.mpr ⟨z,z.property,(hf z _).2.symm⟩
      intro hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      let z : Z := ⟨x,hx⟩
      exact mem_image.mpr ⟨f z (g z),mem_image_of_mem _ (mem_univ z),(hf z _).2⟩
    refine mem_filter.mpr ⟨mem_copies.mpr ⟨?_,size,bij.transfer size eq.ge⟩,eq⟩
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact (hf z _).1
  have inj : Function.Injective S := by
    intro g q eq
    funext z
    have mem : f z (g z) ∈ S q := eq ▸
      (mem_image_of_mem (fun z => f z (g z)) (mem_univ z))
    obtain ⟨w,_,h⟩ := mem_image.mp mem
    have := sep w z _ _ h
    subst w
    exact (f z).injective h.symm
  have low := card_le_card_of_injOn (s := univ)
    (t := classOf a b U (pattern a b Z)) S (fun x _ => maps x) inj.injOn
  simpa only [card_univ,Fintype.card_fun,Fintype.card_coe,sz,Fintype.card_fin] using low

def bucket (a b : V → I) (U : Finset V) (A : Finset Label) (e : Label) :=
  (copies a b U).filter fun Z => e ∈ pattern a b Z ∧ pattern a b Z ⊆ insert e A

theorem bucket_lower (h : Witness (wt a b U) (bad a b U) A e) :
    wt a b U e ^ 4 ≤ #(bucket a b U A e) := by
  obtain ⟨E,⟨Z,hZ,rfl⟩,he,hs,hw⟩ := h
  apply (class_lower hZ hw).trans
  apply card_le_card
  intro Y hY
  obtain ⟨hY,eq⟩ := mem_filter.mp hY
  exact mem_filter.mpr ⟨hY,by rw [eq]; exact ⟨he,hs⟩⟩

theorem buckets (hd : Disjoint R A)
    (hw : ∀ e ∈ R, Witness (wt a b U) (bad a b U) A e) :
    ∑ e ∈ R, wt a b U e ^ 4 ≤ #(copies a b U) := by
  have dis : (R : Set Label).PairwiseDisjoint (bucket a b U A) := by
    intro e he f _ ne
    apply disjoint_left.mpr
    intro Z hz hy
    have := (mem_filter.mp hy).2.2 (mem_filter.mp hz).2.1
    exact disjoint_left.mp hd he ((mem_insert.mp this).resolve_left ne)
  apply (sum_le_sum fun e he => bucket_lower (hw e he)).trans
  rw [← card_biUnion dis]
  exact card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)

#print axioms class_lower
#print axioms buckets
end Bounds811.Octet
