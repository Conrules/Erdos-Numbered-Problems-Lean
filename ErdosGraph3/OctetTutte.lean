import ErdosGraph3.RainbowBarrier
import ErdosGraph3.OctetMasks

/-!
# Retaining odd component sizes in a Tutte obstruction

This version of the finite barrier construction records the
parity of every part as well as their number.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open SimpleGraph
open scoped Classical
variable {A : Type*} [Fintype A] {G : SimpleGraph A}

private theorem two_more {a b n : ℕ} (hn : Even n) (le : a ≤ n) (lt : a < b)
    (odd : Odd b ↔ Odd (n-a)) : a+2 ≤ b := by
  rw [Nat.even_iff] at hn
  simp only [Nat.odd_iff] at odd
  have x : n = n-a+a := by omega
  omega

theorem odd_barrier (he : Even (Fintype.card A))
    (no : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) : ∃ h : Barrier G, ∀ B ∈ h.parts, Odd #B := by
  obtain ⟨u,hu⟩ := exists_isTutteViolator (G := G)
    (fun M h => no ⟨M,h⟩) (by simpa using he)
  let D := (⊤ : G.Subgraph).deleteVerts u
  let H := D.coe
  let f := fun c : H.ConnectedComponent => c.supp.toFinset.image Subtype.val
  have mem : ∀ c : H.ConnectedComponent, ∀ v : D.verts,
      (v:A) ∈ f c ↔ v ∈ c.supp := by
    intro c v
    simp [f]
  have inj : Function.Injective f := by
    intro c e eq
    apply ConnectedComponent.supp_injective
    ext v
    rw [← mem,← mem,eq]
  have odd : Odd H.oddComponents.ncard ↔ Odd (Fintype.card A-u.ncard) := by
    rw [odd_ncard_oddComponents]
    have e : D.verts = uᶜ := by ext; simp [D]
    rw [Nat.card_coe_set_eq,e,Set.ncard_compl,Nat.card_eq_fintype_card]
  have many := two_more he (by simpa using Set.ncard_le_card u)
    (show u.ncard < H.oddComponents.ncard from hu) odd
  refine ⟨⟨u.toFinset,H.oddComponents.toFinset.image f,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [card_image_of_injective _ inj,← Set.ncard_eq_toFinset_card',
      ← Set.ncard_eq_toFinset_card']
    exact many
  · intro B hB
    obtain ⟨c,_,rfl⟩ := mem_image.mp hB
    apply Finset.disjoint_left.mpr
    intro i hi iu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hi
    exact v.2.2 (Set.mem_toFinset.mp iu)
  · intro B hB i hi j adj
    obtain ⟨c,_,rfl⟩ := mem_image.mp hB
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    by_cases h : j ∈ u
    · exact mem_union_right _ (Set.mem_toFinset.mpr h)
    let w : D.verts := ⟨j,Set.mem_univ _,h⟩
    have a : H.Adj v w := Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
      ⟨v.2.1,v.2.2,w.2.1,w.2.2,Subgraph.top_adj.mpr adj⟩)
    exact mem_union_left _ ((mem c w).mpr ((c.mem_supp_congr_adj a).mp
      (Set.mem_toFinset.mp hv)))
  · intro B hB
    obtain ⟨c,_,rfl⟩ := mem_image.mp hB
    obtain ⟨v,hv⟩ := c.nonempty_supp
    exact ⟨v,(mem c v).mpr hv⟩
  · intro B hB C hC ne
    obtain ⟨b,_,rfl⟩ := mem_image.mp hB
    obtain ⟨c,_,rfl⟩ := mem_image.mp hC
    apply Finset.disjoint_left.mpr
    intro i hi hic
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (show i ∈ f b from hi)
    have eq : b = c := ((b.mem_supp_iff v).mp (Set.mem_toFinset.mp hv)).symm.trans
      ((c.mem_supp_iff v).mp ((mem c v).mp hic))
    exact ne (congrArg f eq)

  · intro B hB
    change B ∈ H.oddComponents.toFinset.image f at hB
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hB
    change Odd #(c.supp.toFinset.image Subtype.val)
    rw [card_image_of_injective _ Subtype.val_injective,← Set.ncard_eq_toFinset_card']
    exact (show c ∈ H.oddComponents from Set.mem_toFinset.mp hc)

#print axioms odd_barrier
end Bounds811.Octet
