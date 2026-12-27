import ErdosGraph3.TwelveCopies
import Mathlib.Data.Fintype.Perm

/-!
# Removing labels from a copy of K(3,4)

An unlabelled copy is a pair of vertex sets, one of size four
and the other of size three, realized by a rainbow labelling.
The two sides cannot be exchanged because their sizes differ.
Exactly 4! · 3! labellings give each pair of sets.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {n : ℕ}

def shape (z : Lab V) : Finset V × Finset V :=
  (univ.image z.1,univ.image z.2)

theorem Rainbow.shape_size {z : Lab V} (h : Rainbow c z) :
    #(shape z).1 = 4 ∧ #(shape z).2 = 3 ∧ Disjoint (shape z).1 (shape z).2 := by
  unfold shape
  simp only [card_image_of_injective _ h.rows,card_image_of_injective _ h.cols,card_univ,
    Fintype.card_fin,true_and]
  apply disjoint_left.mpr
  intro x ha hb
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,he⟩ := mem_image.mp hb
  exact h.off i j he.symm

abbrev Orders := Equiv.Perm R × Equiv.Perm J

def reorder (z : Lab V) (p : Orders) : Lab V := (z.1 ∘ p.1,z.2 ∘ p.2)

theorem reorder_inj {z : Lab V} (h : Rainbow c z) :
    Function.Injective (reorder z) := by
  intro p q he
  apply Prod.ext
  · apply Equiv.ext
    intro i
    exact h.rows (congrFun (congrArg Prod.fst he) i)
  · apply Equiv.ext
    intro j
    exact h.cols (congrFun (congrArg Prod.snd he) j)

theorem reorder_shape (z : Lab V) (p : Orders) : shape (reorder z p) = shape z := by
  have e {α : Type} [Fintype α] (f : α → V) (σ : Equiv.Perm α) :
      univ.image (f ∘ σ) = univ.image f := by
    ext x
    simp only [mem_image,mem_univ,true_and,Function.comp_apply]
    symm
    exact σ.surjective.exists
  exact Prod.ext (e z.1 p.1) (e z.2 p.2)

theorem reorder_valid {z : Lab V} (h : Rainbow c z) (p : Orders) :
    Rainbow c (reorder z p) := by
  refine ⟨fun _ _ => h.off _ _,?_⟩
  exact h.distinct.comp (Equiv.prodCongr p.1 p.2).injective

theorem perm_of_image {α : Type*} [Fintype α] (f g : α → V)
    (hg : Function.Injective g) (he : univ.image f = univ.image g) :
    ∃ σ : Equiv.Perm α, f ∘ σ = g := by
  have h (i : α) : ∃ j, f j = g i := by
    have hm : g i ∈ univ.image f := he.symm ▸ mem_image_of_mem g (mem_univ i)
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact ⟨j,hj⟩
  choose σ hσ using h
  have hi : Function.Injective σ := by
    intro i j e
    exact hg ((hσ i).symm.trans ((congrArg f e).trans (hσ j)))
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi),funext hσ⟩

variable [Fintype V]

def copies34 (c : V → V → I) := (copies c univ).image shape

def number (c : V → V → I) := #(copies34 c)

theorem labels_per_shape {p : Finset V × Finset V} (hp : p ∈ copies34 c) :
    #(fibre (copies c univ) shape p) = 144 := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  have hr := (in_copies.mp hz).1
  have e : fibre (copies c univ) shape (shape z) = univ.image (reorder z) := by
    ext w
    constructor
    · intro hw
      obtain ⟨hc,h⟩ := in_fibre.mp hw
      have hb := (in_copies.mp hc).1
      obtain ⟨σ,hs⟩ := perm_of_image z.1 w.1 hb.rows (congrArg Prod.fst h.symm)
      obtain ⟨π,ht⟩ := perm_of_image z.2 w.2 hb.cols (congrArg Prod.snd h.symm)
      exact mem_image.mpr ⟨(σ,π),mem_univ _,Prod.ext hs ht⟩
    intro hw
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    exact in_fibre.mpr ⟨in_copies.mpr ⟨reorder_valid hr a,fun _ => mem_univ _,
      fun _ => mem_univ _⟩,reorder_shape z a⟩
  rw [e,card_image_of_injective _ (reorder_inj hr),card_univ,
      Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,Fintype.card_fin,Fintype.card_fin]
  decide

theorem forget_labels (c : V → V → I) : labelled c = 144*number c := by
  have eq := sum_congr (s₁ := copies34 c) rfl (fun p hp => labels_per_shape hp)
  unfold fibre at eq
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem
    (fun z hz => show shape z ∈ copies34 c from mem_image_of_mem _ hz),
    sum_const,smul_eq_mul,mul_comm] at eq
  exact eq

#print axioms Rainbow.shape_size
#print axioms forget_labels
end Bounds811.Twelve
