import ErdosGraph3.InducedMetricSize

/-!
# When a degree-two vertex can be suppressed

An edge already present between the two neighbours would form
a triangle of insufficient weight. A fresh shortcut can take the sum
of the two old lengths.
-/

noncomputable section
namespace Bounds614.Metric
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

lemma no_shortcut (p : Pairs (H ∪ spokes x S)) (d : Dense (H ∪ spokes x S) 4)
    (l : Lower w (H ∪ spokes x S) k) (m : 2*mass w (H ∪ spokes x S) < 11*k)
    (b : x ∉ nodes H) (q : x ∉ S) (v : #S = 2) : S ∉ H := by
  intro i
  have y := sub_dense (r:=3) b q v d (by decide)
  have h := Metric.rank_four (p.sub subset_union_left) y (l.sub subset_union_left)
  have f := short_edge p d l m (mem_union_left _ i)
  have a : x ∉ nodes ({S} : Finset (Finset V)) := by rw [nodes_single];exact q
  obtain ⟨u,t⟩ := star_count a q (card_pos.mp (by omega))
  rw [nodes_single,union_idempotent,v] at t
  rw [card_singleton,v] at u
  have j : Dense ({S} ∪ spokes x S) 0 :=
    ⟨card_pos.mp (by omega),by omega⟩
  have r := l.dense p (union_subset_union (singleton_subset_iff.mpr i) (Subset.refl _)) j
  rw [mass_join _ (apart_spokes _ b)] at m
  rw [mass_join _ (apart_spokes _ a),show mass w {S} = w S by simp [mass]] at r
  omega

def bypass (w : Finset V → ℕ) (x : V) (S e : Finset V) : ℕ :=
  if e = S then mass w (spokes x S) else w e

lemma unchanged (w : Finset V → ℕ) (x : V) (a : S ∉ H) :
    mass (bypass w x S) H = mass w H :=
  sum_congr rfl fun e j => if_neg (show e ≠ S from fun u => a (u ▸ j))

lemma conserved (w : Finset V → ℕ) (b : x ∉ nodes H) (a : S ∉ H) :
    mass (bypass w x S) (insert S H) = mass w (H ∪ spokes x S) := by
  rw [mass_join _ (apart_spokes _ b),mass,sum_insert a]
  change bypass w x S S + mass (bypass w x S) H = _
  rw [unchanged _ _ a,bypass,if_pos rfl,add_comm]

#print axioms no_shortcut
#print axioms unchanged
#print axioms conserved
end Bounds614.Metric
