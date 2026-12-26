import ErdosGraph3.StarParity

/-!
# A local restriction along a triangle edge

Use the injection of Alcántara, section 2 of
https://github.com/juanfran/erdos-552-cycle-star/blob/1875435/PROOF.md.
Each unpaired neighbour of y has a red neighbour in the defect
neighbourhood of x. The four-cycle exclusion makes these choices
distinct and keeps them away from the unpaired neighbours of x.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m r : ℕ} {x y w : V}

theorem Near.switch (h : Near G m r) (a : G.Adj x y) (b : (gap G).Adj y w) :
    ∃ z, (gap G).Adj x z ∧ G.Adj w z := by
  have e : (M G * M (gap G)) x w = (M (gap G) * M G) x w := by rw [h.commute]
  rw [counts,counts,Nat.cast_inj] at e
  have u : y ∈ G.neighborFinset x ∩ (gap G).neighborFinset w :=
    mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr a,
      ((gap G).mem_neighborFinset _ _).mpr b.symm⟩
  have p := card_pos.mpr ⟨y,u⟩
  rw [e] at p
  obtain ⟨z,hz⟩ := card_pos.mp p
  exact ⟨z,by simpa using hz⟩

theorem Near.local_bound (h : Near G m r) (a : G.Adj x y) (b : ¬ (gap G).Adj x y) :
    #(unpaired G x) + #(unpaired G y) ≤ r := by
  let T := (gap G).neighborFinset x \ unpaired G x
  have ex (w : V) (hw : w ∈ unpaired G y) : ∃ z ∈ T, G.Adj w z := by
    obtain ⟨yw,uw⟩ := mem_unpaired.mp hw
    obtain ⟨z,xz,wz⟩ := h.switch a uw
    have ne : x ≠ w := fun e => b (e ▸ uw.symm)
    refine ⟨z,mem_sdiff.mpr ⟨((gap G).mem_neighborFinset _ _).mpr xz,?_⟩,wz⟩
    intro t
    have q := h.thin ne (mem_unpaired.mp t).1 wz a yw.symm
    exact b (q ▸ xz)
  have ht : #(unpaired G y) ≤ #T := by
    let f : ↥(unpaired G y) → ↥T := fun i =>
      ⟨(ex i i.property).choose,(ex i i.property).choose_spec.1⟩
    have adj (i : ↥(unpaired G y)) : G.Adj i.val (f i).val :=
      (ex i i.property).choose_spec.2
    apply card_le_card_of_injective (f := f)
    intro i j e
    have u : (gap G).Adj x (f i).val :=
      ((gap G).mem_neighborFinset _ _).mp (mem_sdiff.mp (f i).property).1
    have ne : y ≠ (f i).val := fun q => b (q.symm ▸ u)
    have v := adj j
    rw [← e] at v
    exact Subtype.ext (h.thin ne (mem_unpaired.mp i.property).1 (adj i).symm
      (mem_unpaired.mp j.property).1 v.symm)
  have s : unpaired G x ⊆ (gap G).neighborFinset x := inter_subset_right
  have e : #T + #(unpaired G x) = r := by
    unfold T
    rw [card_sdiff_add_card_eq_card s,card_neighborFinset_eq_degree,h.missing]
  omega

#print axioms Near.local_bound
end Bounds552
