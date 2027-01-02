import ErdosGraph3.StarCubicUnique

/-!
# Three red neighbours in complete defect components force completeness

If z is in the closed defect neighbourhood of x but not
that of a defect neighbour y, every complete component
seen by x gives a red two-step walk from z to one of
the two other defect neighbours of y. Thinness makes
these destinations distinct.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

namespace Frame
variable (h : Frame G m)

include h


lemma detour (p : (gap G).Adj x y) (q : z ∈ block G x) (n : z ∉ block G y)
    (i : Solid G a) (u : G.Adj x a) :
    ∃ b ∈ ((gap G).neighborFinset y).erase x,
      ∃ v ∈ block G a, G.Adj z v ∧ G.Adj b v := by
  obtain ⟨v,r,s⟩ := h.transport u q
  obtain ⟨w,t,l⟩ := h.transport u (block_mem.mpr (.inr p))
  have vr : v ∈ block G w := by rw [i _ t]; exact r
  obtain ⟨b,f,g⟩ := h.transport l.symm vr
  have new : b ∉ block G x := by
    intro bp
    have a := h.unique_lift (i.extend r) q bp s g.symm
    exact n (a.symm ▸ f)
  have bx : b ≠ x := fun e => new (block_mem.mpr (.inl e))
  have by' : b ≠ y := fun e => new (block_mem.mpr (.inr (e.symm ▸ p)))
  exact ⟨b,mem_erase.mpr ⟨bx,((gap G).mem_neighborFinset _ _).mpr
    ((block_mem.mp f).resolve_left by')⟩,v,r,s,g.symm⟩

lemma outside (i : ¬ Solid G x) : #(solids G ∩ G.neighborFinset x) ≤ 2 := by
  unfold Solid at i
  push Not at i
  obtain ⟨y,e,ne⟩ := i
  have xy : (gap G).Adj x y :=
    (block_mem.mp e).resolve_left (fun a => ne (congrArg (block G) a))
  have w : ¬ block G x ⊆ block G y := fun s =>
    ne (eq_of_subset_of_card_le s (by rw [h.block_size,h.block_size])).symm
  obtain ⟨z,q,n⟩ := not_subset.mp w
  let S := solids G ∩ G.neighborFinset x
  let T := ((gap G).neighborFinset y).erase x
  have j (a : ↥S) : Solid G a.val ∧ G.Adj x a.val := by
    simpa only [S,solids,mem_inter,mem_filter,mem_univ,true_and,mem_neighborFinset]
      using a.property
  choose b r v s t l using fun a : ↥S => h.detour xy q n (j a).1 (j a).2
  have small : #S ≤ #T := by
    apply card_le_card_of_injective (f := fun a => ⟨b a,r a⟩)
    intro a c ac
    have eq : b a = b c := congrArg Subtype.val ac
    have u : b a ∈ block G y :=
      block_mem.mpr (.inr (((gap G).mem_neighborFinset _ _).mp (mem_erase.mp (r a)).2))
    have d : z ≠ b a := fun f => n (f.symm ▸ u)
    have yv : v a = v c := h.thin d (t a) (l a) (t c) (by rw [eq];exact l c)
    have f : block G a.val = block G c.val := by
      rw [← (j a).1 _ (s a),yv,(j c).1 _ (s c)]
    exact Subtype.ext ((j a).1.unique (block_mem.mpr (.inl rfl))
      (by rw [f]; exact block_mem.mpr (.inl rfl)) (j a).2 (j c).2)
  have sz : #T = 2 := by
    unfold T
    rw [card_erase_of_mem (((gap G).mem_neighborFinset y x).mpr xy.symm),
      card_neighborFinset_eq_degree,h.missing]
  exact small.trans_eq sz

end Frame
#print axioms Frame.detour
#print axioms Frame.outside
end Bounds552.Cubic
