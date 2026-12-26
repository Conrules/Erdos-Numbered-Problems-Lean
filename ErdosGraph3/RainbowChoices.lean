import ErdosGraph3.RainbowResilience
import Mathlib.Data.Fintype.BigOperators

/-!
# Independent choices of the middle vertices

Delete the columns whose ordered colour pair has multiplicity at most k.
This forbids at most m² k vertices. If this ban can be tolerated, each
chosen vertex can be independently replaced in at least k+1 ways.
-/

noncomputable section
namespace Bounds811
open Finset
open scoped Classical
variable {A V : Type*} [Fintype V] [Fintype A] {c : V → V → A} {x y : V} {k r : ℕ}

def copiesAt (c : V → V → A) (x y : V) : Finset (Finset V) :=
  univ.filter fun Z => x ≠ y ∧ #Z*2 = Fintype.card A ∧
    (∀ z ∈ Z, x ≠ z ∧ y ≠ z) ∧
    Function.Bijective (fun p : Z × Bool => leg c x y p.1 p.2)

def layer (c : V → V → A) (x y : V) (p : A × A) : Finset V :=
  univ.filter fun z => x ≠ z ∧ y ≠ z ∧ (c x z,c y z) = p

def rare (c : V → V → A) (x y : V) (k : ℕ) : Finset V :=
  univ.biUnion fun p : A × A =>
    if #(layer c x y p) ≤ k then layer c x y p else ∅

theorem rare_card (c : V → V → A) (x y : V) (k : ℕ) :
    #(rare c x y k) ≤ Fintype.card A^2*k := by
  unfold rare
  apply le_trans (card_biUnion_le_card_mul _ _ k ?_)
  · simp [sq]
  intro p _
  split
  · assumption
  · simp

theorem layer_choice {z : V} (xz : x ≠ z) (yz : y ≠ z) (good : z ∉ rare c x y k) :
    ∃ f : Fin (k+1) ↪ V, ∀ i, x ≠ f i ∧ y ≠ f i ∧
      c x (f i) = c x z ∧ c y (f i) = c y z := by
  let p := (c x z,c y z)
  have large : k < #(layer c x y p) := by
    by_contra! low
    refine good (mem_biUnion.mpr ⟨p,mem_univ _,?_⟩)
    rw [if_pos low]
    exact mem_filter.mpr ⟨mem_univ _,xz,yz,rfl⟩
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k+1)) ≤ Fintype.card (layer c x y p) by simpa using large)
  refine ⟨a.trans (Function.Embedding.subtype _),?_⟩
  intro i
  obtain ⟨l,r,e⟩ := (mem_filter.mp (a i).2).2
  exact ⟨l,r,congrArg Prod.fst e,congrArg Prod.snd e⟩

omit [Fintype V] [Fintype A] in
private theorem image_bij {Z : Finset V} (b : Z → V)
    (eq : ∀ z i, leg c x y (b z) i = leg c x y z i)
    (bij : Function.Bijective (fun p : Z × Bool => leg c x y p.1 p.2)) :
    Function.Bijective (fun p : ↥(univ.image b) × Bool =>
      leg c x y p.1 p.2) := by
  constructor
  · rintro ⟨⟨z,hz⟩,i⟩ ⟨⟨w,hw⟩,j⟩ e
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    obtain ⟨f,_,rfl⟩ := mem_image.mp hw
    change leg c x y (b a) i = leg c x y (b f) j at e
    rw [eq,eq] at e
    have q : (a,i) = (f,j) := bij.1 e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
    rfl
  · intro i
    obtain ⟨⟨z,j⟩,e⟩ := bij.2 i
    exact ⟨(⟨b z,mem_image_of_mem _ (mem_univ z)⟩,j),(eq z j).trans e⟩

theorem strong_count (h : StrongPair c (Fintype.card A^2*k) x y)
    (size : Fintype.card A = r*2) :
    (k+1)^r ≤ #(copiesAt c x y) := by
  obtain ⟨ne,Z,sz,good,bij⟩ := h _ (rare_card c x y k)
  have num : #Z = r := by omega
  have pick : ∀ z : Z, ∃ f : Fin (k+1) ↪ V, ∀ i, x ≠ f i ∧ y ≠ f i ∧
      c x (f i) = c x z ∧ c y (f i) = c y z := by
    intro z
    obtain ⟨a,b,q⟩ := good z z.property
    exact layer_choice a b q
  choose f hf using pick
  have sep : ∀ z w : Z, ∀ i j, f z i = f w j → z = w := by
    intro z w i j e
    have a : c x z = c x w := by
      rw [← (hf z i).2.2.1,e,(hf w j).2.2.1]
    have u : (z,true) = (w,true) := bij.1 a
    exact congrArg Prod.fst u
  let S := fun g : Z → Fin (k+1) => univ.image (fun z => f z (g z))
  have maps : ∀ g, S g ∈ copiesAt c x y := by
    intro g
    refine mem_filter.mpr ⟨mem_univ _,ne,?_,?_,?_⟩
    · have inj : Function.Injective (fun z => f z (g z)) := fun z w => sep z w _ _
      simpa only [S,card_image_of_injective _ inj,card_univ,Fintype.card_coe] using sz
    · intro v hv
      obtain ⟨z,_,rfl⟩ := mem_image.mp hv
      exact ⟨(hf z (g z)).1,(hf z (g z)).2.1⟩
    · refine image_bij (Z := Z) (fun z => f z (g z)) ?_ bij
      intro z i
      simp [leg,(hf z (g z)).2.2.1,(hf z (g z)).2.2.2]
  have inj : Function.Injective S := by
    intro g a eq
    funext z
    have mem : f z (g z) ∈ S a := eq ▸ (mem_image_of_mem (fun z => f z (g z)) (mem_univ z))
    obtain ⟨w,_,e⟩ := mem_image.mp mem
    have wz := sep w z _ _ e
    subst w
    exact (f z).injective e.symm
  have a := card_le_card_of_injOn (s := univ) (t := copiesAt c x y)
    S (fun g _ => maps g) inj.injOn
  simpa only [card_univ,Fintype.card_fun,Fintype.card_coe,num,Fintype.card_fin] using a

#print axioms strong_count
end Bounds811
