import ErdosGraph3.TwelveArc
import ErdosGraph3.TwelveLift

/-!
# Diagonal-colour errors between different core groups

For s=d−l, count oriented edges of the diagonal colour. Removing
12l+1 vertices costs at most that many times d at the far end.
Subtracting within-group edges leaves at least 11d−12l(l+1)
ordered errors. The linear term in l cancels against the change
in the sizes of the internal groups.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {d s e l k : ℕ}

variable {τ : V → I}

def cross (c : V → V → I) (U : I → Finset V) (τ : V → I) :=
  arcs (union U) (union U) (fun x y => τ x ≠ τ y ∧ c x y = 11)

theorem Core.in_group (h : Core c U s e) (ht : Correct U τ) :
    #(arcs (union U) (union U) (fun x y => x ≠ y ∧ τ x = τ y)) ≤
      #(union U)*(s-1) := by
  rw [count_arcs]
  have hw (x : V) (hx : x ∈ union U) :
      #{y ∈ union U | x ≠ y ∧ τ x = τ y} ≤ s-1 := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    have sub : {y ∈ union U | x ≠ y ∧ τ x = τ y} ⊆ (U i).erase x := by
      intro y hy
      obtain ⟨hy,ne,eq⟩ := mem_filter.mp hy
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
      have e : i = j := (ht _ _ hi).symm.trans (eq.trans (ht _ _ hj))
      exact mem_erase.mpr ⟨ne.symm,e.symm ▸ hj⟩
    have := card_le_card sub
    rwa [card_erase_of_mem hi,h.size] at this
  simpa using sum_le_sum hw

variable [Fintype V] [Nonempty V]

theorem Core.cross_count (h : Core c U s e) (hc : Balanced c d) (ht : Correct U τ)
    (hl : s+l = d) :
    11*d ≤ #(cross c U τ) + 12*l*(l+1) := by
  let A := union U
  let D := arcs A A (fun x y => x ≠ y ∧ τ x = τ y)
  let E := cross c U τ
  let B := arcs univ Aᶜ (edge c 11)
  have sub : arcs A univ (edge c 11) ⊆ E ∪ D ∪ B := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,_,ne,he⟩ := in_arcs.mp hx
    by_cases hy : y ∈ A
    · apply mem_union_left
      by_cases ha : τ x = τ y
      · exact mem_union_right _ (in_arcs.mpr ⟨hx,hy,ne,ha⟩)
      exact mem_union_left _ (in_arcs.mpr ⟨hx,hy,ha,he⟩)
    exact mem_union_right _ (in_arcs.mpr ⟨mem_univ _,mem_compl.mpr hy,ne,he⟩)
  have hD : #D ≤ #A*(s-1) := h.in_group ht
  have hB : #B = #Aᶜ*d := edge_last hc _ _
  have hm := (card_le_card sub).trans (card_union_le _ _)
  have ht' := (card_union_le E D).trans (Nat.add_le_add_left hD _)
  have hA : #A = 12*s := h.size_union
  obtain ⟨x⟩ := ‹Nonempty V›
  have hn := hc.order x
  rw [Fintype.card_fin] at hn
  have ha : #Aᶜ = 12*l+1 := by have := card_add_card_compl A; omega
  rw [edge_first hc,hB,hA,ha] at hm
  rw [hA] at ht'
  have hsub : 12*s*(s-1) + 12*s = 12*s*s := by
    cases s with
    | zero => simp
    | succ s => rw [Nat.succ_sub_one]; ring
  change 11*d ≤ #E + _
  rw [← hl] at hm ⊢
  linarith only [ht',hm,hsub]

theorem Core.ordinary (h : Core c U s e) (hc : Balanced c d) (hl : s+l = d)
    (hk : k+3*e ≤ s) :
    1440*((11*d - 12*l*(l+1))*k^5) ≤ #(copies c (union U)) := by
  obtain ⟨τ,ht⟩ := h.label
  have low : 11*d - 12*l*(l+1) ≤ #(cross c U τ) :=
    Nat.sub_le_iff_le_add.mpr (h.cross_count hc ht hl)
  have near (x : V) (hx : x ∈ union U) : Close c U x (τ x) s e := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    rw [ht _ _ hi]
    exact h.near _ _ hi
  have hE := lift_edges (l := 120) hc h ht (Finset.Subset.refl _)
    (by omega : k+e+2*e ≤ s) near (cross c U τ) (by
      intro x y hxy
      obtain ⟨hx,hy,ne,he⟩ := in_arcs.mp hxy
      refine ⟨hx,hy,fun eq => ne (congrArg τ eq),?_,?_⟩
      · rw [he]
        exact Ne.symm ((diag_iff _ _).not.mpr ne)
      · rw [he]
        exact extra_count ne)
  exact le_trans (by linarith only [Nat.mul_le_mul_right (k^5) low]) hE

#print axioms Core.ordinary
end Bounds811.Twelve
