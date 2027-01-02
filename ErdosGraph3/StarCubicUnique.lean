import ErdosGraph3.StarCubicExcept

/-!
# The red transport to a complete defect component is locally bijective

Every red edge lifts a closed defect neighbourhood into
the opposite one. When a target lies in a four-clique
component there is at most one preimage in each source
neighbourhood. The reverse bound uses commutation.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


variable {w : V}

omit [DecidableRel G.Adj] in
lemma Solid.extend (i : Solid G x) (p : y ∈ block G x) : Solid G y := by
  intro z r
  rw [i _ p] at r ⊢
  exact i _ r

omit [DecidableRel G.Adj] in
lemma Solid.unique (i : Solid G x) (p : y ∈ block G x) (q : z ∈ block G x)
    (a : G.Adj w y) (b : G.Adj w z) : y = z := by
  rw [← i _ p] at q
  exact ((block_mem.mp q).resolve_right (fun e => (gap_iff.mp e).2 w a.symm b.symm)).symm

lemma Solid.sparse (i : Solid G x) (w : V) :
    #((gap G).neighborFinset x ∩ G.neighborFinset w) ≤ 1 := by
  refine card_le_one_iff.mpr ?_
  intro y z r s
  simp only [mem_inter,mem_neighborFinset] at r s
  exact i.unique (block_mem.mpr (.inr r.1)) (block_mem.mpr (.inr s.1)) r.2 s.2

namespace Frame
variable (h : Frame G m)
include h

lemma transport (p : G.Adj x a) (u : z ∈ block G x) :
    ∃ v ∈ block G a, G.Adj z v := by
  rcases block_mem.mp u with rfl | e
  · exact ⟨a,block_mem.mpr (.inl rfl),p⟩
  obtain ⟨v,r,s⟩ := h.toNear.switch p.symm e
  exact ⟨v,block_mem.mpr (.inr r),s⟩

lemma unique_lift (i : Solid G a) (p : y ∈ block G x) (q : z ∈ block G x)
    (u : G.Adj y a) (v : G.Adj z a) : y = z := by
  rcases block_mem.mp p with rfl|r
  · exact ((block_mem.mp q).resolve_right (fun e => (gap_iff.mp e).2 a u v)).symm
  rcases block_mem.mp q with rfl|s
  · exact ((gap_iff.mp r).2 a v u).elim
  have e : (M G * M (gap G)) a x = (M (gap G) * M G) a x := by rw [h.commute]
  rw [counts,counts,Nat.cast_inj] at e
  have w := i.sparse x
  rw [← e] at w
  exact card_le_one_iff.mp w (by simp only [mem_inter,mem_neighborFinset];exact ⟨u.symm,r⟩)
    (by simp only [mem_inter,mem_neighborFinset];exact ⟨v.symm,s⟩)
end Frame
#print axioms Solid.unique
#print axioms Frame.transport
#print axioms Frame.unique_lift
end Bounds552.Cubic
