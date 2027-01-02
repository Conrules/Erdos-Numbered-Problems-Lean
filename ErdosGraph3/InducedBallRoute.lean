import ErdosGraph3.InducedBallRegion

/-!
# Completing the inside of a route

Record a short route as a vertex set. Only the last vertex
may still need a second neighbour once the root is restored.
-/

noncomputable section
namespace Bounds614.Balls
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds667.Growth (branch branch_head branch_sub branch_tail branch_step assemble fan_size)
variable {o : V} {W R : Finset V}

lemma gain (a : z ∉ T) (e : G.Adj v z) :
    deg G (insert z T) v = deg G T v + 1 := by
  unfold deg near
  rw [filter_insert,if_pos e,card_insert_of_notMem (fun j => a (mem_filter.mp j).1)]

theorem route (e : G.Adj o y)
    (h : z ∈ region G (S.erase o) y l) :
    ∃ T ⊆ region G (S.erase o) y l, y ∈ T ∧ z ∈ T ∧ #T ≤ l+1 ∧
      1 ≤ deg G (insert o T) z ∧ Sees G (T.erase z) (insert o T) := by
  induction l generalizing z with
  | zero =>
    simp only [region,mem_singleton] at h
    subst z
    refine ⟨{y},Subset.refl _,mem_singleton_self _,mem_singleton_self _,by simp,
      card_pos.mpr ⟨o,mem_near.mpr ⟨mem_insert_self _ _,e.symm⟩⟩,?_⟩
    simp [Sees]
  | succ l ih =>
    have d := nested G (S.erase o) y (Nat.le_succ l)
    by_cases c : z ∈ region G (S.erase o) y l
    · obtain ⟨T,i,j,k,b,t,u⟩ := ih c
      exact ⟨T,i.trans d,j,k,by omega,t,u⟩
    have m := h
    rw [region] at m
    obtain ⟨v,j,k⟩ := mem_biUnion.mp ((mem_union.mp m).resolve_left c)
    obtain ⟨b,f⟩ := mem_near.mp k
    obtain ⟨T,i,g,w,q,t,u⟩ := ih j
    have p : z ∉ insert o T := fun r =>
      c (i ((mem_insert.mp r).resolve_left (mem_erase.mp b).1))
    have s := card_insert_le z T
    refine ⟨insert z T,insert_subset h (i.trans d),mem_insert_of_mem g,
      mem_insert_self _ _,by omega,card_pos.mpr ⟨v,mem_near.mpr
        ⟨mem_insert_of_mem (mem_insert_of_mem w),f.symm⟩⟩,?_⟩
    rw [insert_comm o z]
    intro x r
    by_cases b' : x = v
    · subst x
      rw [gain p f]
      omega
    have g' := (mem_insert.mp (mem_erase.mp r).2).resolve_left (mem_erase.mp r).1
    exact (u x (mem_erase.mpr ⟨b',g'⟩)).trans (mono G (subset_insert _ _) x)

#print axioms route
end Bounds614.Balls
