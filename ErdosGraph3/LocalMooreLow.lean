import ErdosGraph3.LocalMooreThirteen

/-!
# A matching and an edge outside it

The six high-degree vertices induce a perfect matching. Each
low-degree vertex sees at least two of the six. Counting incidences
also forces two adjacent low-degree vertices.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

lemma paired (f : Frame G S 14) (i : x ∈ high G S) :
    deg G (high G S) x = 1 := by
  have a := f.neighbours i
  have v := equality f (high_sub _ _ i)
  by_contra b
  rw [left,right,if_pos i,if_pos i,show deg G (high G S) x = 0 by omega,bonus] at v
  omega

lemma outside (f : Frame G S 14) (i : x ∈ S) (j : x ∉ high G S) :
    2 ≤ deg G (high G S) x := by
  have v := equality f i
  rw [left,right,if_neg j,if_neg j] at v
  by_contra! b
  obtain t|t : deg G (high G S) x = 0 ∨ deg G (high G S) x = 1 := by omega
  · rw [t] at v;omega
  rw [t] at v
  omega

theorem low_edge (f : Frame G S 14) :
    ∃ x ∈ S, ∃ y ∈ S, x ∉ high G S ∧ y ∉ high G S ∧ G.Adj x y := by
  by_contra t
  have v (x) (i : x ∈ S) :
      deg G S x ≤ deg G (high G S) x + (if x ∈ high G S then 3 else 0) := by
    split
    · rename_i j
      rw [(high_def.mp j).2,paired f j]
    rename_i j
    rw [add_zero]
    refine card_le_card (show near G S x ⊆ near G (high G S) x from ?_)
    intro y u
    obtain ⟨k,e⟩ := mem_near.mp u
    exact mem_near.mpr ⟨Classical.byContradiction fun a => t ⟨x,i,y,k,j,a,e⟩,e⟩
  have w := sum_le_sum v
  rw [handshake,f.mass,sum_add_distrib,swap,totals,mark_sum (high_sub _ _),sum_const,
    smul_eq_mul,six f] at w
  omega
#print axioms paired
#print axioms outside
#print axioms low_edge
end Bounds667.Moore
