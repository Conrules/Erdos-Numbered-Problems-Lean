import ErdosGraph3.OctetLoss
import ErdosGraph3.RainbowChoices

/-!
# Using eight designated vertices of a complete graph

The common columns omit all eight vertices. An individual pair
can use all columns except its two poles, so the deficit for this
pair is at most one. The arbitrary diagonal values of the edge
colouring make no contribution.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {c : V → V → I} {d : ℕ}

def common (x : I → V) := (univ.image x)ᶜ

def others (x y : V) : Finset V := {z | x ≠ z ∧ y ≠ z}

def columns (x : I → V) (p : I × I) := others (x p.1) (x p.2)

def overlap (c : V → V → I) (x : I → V) :=
  ∑ p ∈ pairs, agreement c (x p.1) (x p.2)

theorem common_cap (hc : Balanced c d) (x : I → V) (i : I) :
    cap (c (x i)) (common x) d := by
  intro a
  rw [← hc.degree (x i) a]
  apply card_le_card
  intro z hz
  obtain ⟨hz,h⟩ := mem_filter.mp hz
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨?_,h⟩
  intro eq
  exact mem_compl.mp hz (mem_image.mpr ⟨i,mem_univ _,eq⟩)

theorem common_size (hc : Balanced c d) (x : I → V) :
    8*d ≤ #(common x)+7 := by
  have ho := hc.order (x 0)
  have hu := card_image_le (s := univ) (f := x)
  rw [card_univ,Fintype.card_fin] at hu
  rw [Fintype.card_fin] at ho
  rw [common,card_compl]
  omega

theorem column_spec (hc : Balanced c d) (x : I → V) (p : I × I) :
    common x ⊆ columns x p ∧ 8*d ≤ #(columns x p)+1 ∧
    cap (c (x p.1)) (columns x p) d ∧ cap (c (x p.2)) (columns x p) d := by
  refine ⟨?_,?_,?_,?_⟩
  · intro z hz
    have h (i : I) : x i ≠ z := fun eq =>
      mem_compl.mp hz (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    exact mem_filter.mpr ⟨mem_univ _,h _,h _⟩
  · have h : columns x p = ({x p.1,x p.2}ᶜ : Finset V) := by
      ext z
      simp [columns,others,ne_comm]
    have hs : #({x p.1,x p.2} : Finset V) ≤ 2 :=
      (card_insert_le _ _).trans (by simp)
    have ho := hc.order (x 0)
    rw [Fintype.card_fin] at ho
    rw [h,card_compl]
    omega
  · intro a
    rw [← hc.degree (x p.1) a]
    apply card_le_card
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨(mem_filter.mp hz).2.1,h⟩
  intro a
  rw [← hc.degree (x p.2) a]
  apply card_le_card
  intro z hz
  obtain ⟨hz,h⟩ := mem_filter.mp hz
  simp only [mem_filter,mem_univ,true_and]
  exact ⟨(mem_filter.mp hz).2.2,h⟩

theorem overlap_eq (c : V → V → I) (x : I → V) :
    loss (fun i => c (x i)) (columns x) = overlap c x := by
  apply sum_congr rfl
  intro p _
  unfold agreement
  congr 1
  ext z
  simp [columns,others,ties,and_assoc]

theorem avoiding {x y : V} (hne : x ≠ y) {B : Finset V}
    (h : Rainbow (c x) (c y) (others x y \ B)) :
    Avoiding c x y B := by
  obtain ⟨Z,hs,sz,bij⟩ := h
  refine ⟨hne,Z,by rw [sz,Fintype.card_fin],?_,bij⟩
  intro z hz
  obtain ⟨hu,hb⟩ := mem_sdiff.mp (hs hz)
  have he := (mem_filter.mp hu).2
  exact ⟨he.1,he.2,hb⟩

#print axioms common_size
#print axioms column_spec
#print axioms overlap_eq
#print axioms avoiding
end Bounds811.Octet
