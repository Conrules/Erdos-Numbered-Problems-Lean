import ErdosGraph3.StarCubicTrace

/-!
# Two neighbours in complete components force a small component

If x has two such neighbours a and b, they lie in distinct
components. Every vertex in the component of x sees a vertex
in each of their two components. The ordered pair of choices
identifies the vertex, so its component has order at most 16.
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

lemma sees (p : G.Adj x a) (u : z ∈ cell G x) :
    ∃ w : ↥(cell G a), G.Adj z w.val := by
  have r := hits_same h.toNear u a
  rw [hit_card,hit_card,Nat.cast_inj] at r
  have s : 0 < #(cell G a ∩ G.neighborFinset z) := by
    rw [r]
    exact card_pos.mpr ⟨a,mem_inter.mpr ⟨self G _,(G.mem_neighborFinset _ _).mpr p⟩⟩
  obtain ⟨w,t⟩ := card_pos.mp s
  exact ⟨⟨w,(mem_inter.mp t).1⟩,(G.mem_neighborFinset _ _).mp (mem_inter.mp t).2⟩

lemma small (p : G.Adj x a) (q : G.Adj x b) (i : Solid G a) (j : Solid G b)
    (e : a ≠ b) : #(cell G x) ≤ 16 := by
  have d (s : ↥(cell G a)) (t : ↥(cell G b)) : s.val ≠ t.val := by
    intro g
    have r : b ∈ cell G a := by rw [same s.property,g]; exact swap t.property
    rw [solid_cell i] at r
    have u := (block_mem.mp r).resolve_left e.symm
    exact (gap_iff.mp u).2 x p.symm q.symm
  choose f u using fun z : ↥(cell G x) => h.sees p z.property
  choose g v using fun z : ↥(cell G x) => h.sees q z.property
  let k := fun z => (f z,g z)
  have w : Function.Injective k := by
    intro y z a
    obtain ⟨r,s⟩ : f y = f z ∧ g y = g z := Prod.mk.inj a
    exact Subtype.ext (h.thin (d (f y) (g y)) (u y).symm (v y).symm
      (by rw [r]; exact (u z).symm) (by rw [s]; exact (v z).symm))
  have t := Fintype.card_le_of_injective k w
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    solid_cell i,solid_cell j,h.block_size,h.block_size] at t
  exact t

lemma remote (x : V) (l : 16 < #(cell G x)) : hit G (solids G) x ≤ 1 := by
  rw [hit_card,Nat.cast_le_one]
  apply card_le_one_iff.mpr
  intro a b r s
  simp only [mem_inter,solids,mem_filter,mem_univ,true_and,mem_neighborFinset] at r s
  exact Classical.byContradiction fun e => l.not_ge (h.small r.2 s.2 r.1 s.1 e)
end Frame
#print axioms Frame.sees
#print axioms Frame.small
#print axioms Frame.remote
end Bounds552.Cubic
