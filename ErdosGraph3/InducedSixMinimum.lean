import ErdosGraph3.InducedTwelveFormula

/-!
# The sixth transition and its minimum degree reduction

A cycle with at most three edges leaves a subgraph with two
more edges than vertices. The two bounds already use the full
budget. Thus degree-two vertices may be suppressed safely.
-/

noncomputable section
namespace Bounds614.Six
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (star_card handshake to_pair)
open Bounds667.Growth (Floor)

open Bounds614.Metric

variable {U W R' : Finset V} {u v : V}

lemma no_three (p : Pairs F) (d : Dense F 5) (l : Lower w F k)
    (m : mass w F < 6*k) : Boundary.Free F := by
  intro J i e
  by_contra! a
  have q : F \ J ⊆ F := sdiff_subset
  have b : Dense (F \ J) 2 := by
    have v := d.2
    have := card_le_card (nodes_sub q)
    have := card_sdiff_of_subset i
    exact ⟨card_pos.mp (by omega),by omega⟩
  have := cover (p.sub q) b (l.sub q) (H:=F \ J) (fun _ t => t.sub)
  have := l.dense p i e
  have t : mass w (F \ J) + mass w J = mass w F := sum_sdiff i
  omega

lemma shortcut (h : Boundary.Free (H ∪ spokes x S))
    (q : x ∉ S) (v : #S = 2) : S ∉ H := by
  intro i
  have a : x ∉ nodes ({S} : Finset (Finset V)) := by rw [nodes_single];exact q
  obtain ⟨u,t⟩ := star_count a q (card_pos.mp (by omega))
  rw [nodes_single,union_idempotent,v] at t
  rw [card_singleton,v] at u
  have j : Dense ({S} ∪ spokes x S) 0 :=
    ⟨card_pos.mp (by omega),by omega⟩
  have := h (union_subset_union (singleton_subset_iff.mpr i) (Subset.refl _)) j
  omega

lemma reduce_degree (p : Pairs F) (t : Tight F 5) (l : Lower w F k)
    (m : mass w F < 6*k) (v : inc F x = 2) :
    ∃ E : Finset (Finset V), ∃ u, Pairs E ∧ Dense E 5 ∧ Lower u E k ∧ mass u E = mass w F ∧
      #(nodes E) < #(nodes F) := by
  obtain ⟨H,S,rfl,b,q,a⟩ := star_split p x
  have d : Dense (H ∪ spokes x S) 5 := ⟨t.active,t.size.ge⟩
  have i := shortcut (no_three p d l m) q (a.trans v)
  refine ⟨insert S H,bypass w x S,?_,(star_dense b q i (a.trans v)).mp d,
    shortcut_lower l p b q (a.trans v),conserved w b i,?_⟩
  · intro f y
    exact (mem_insert.mp y).elim (fun r => by rw [r,a,v]) (fun r => p _ (mem_union_left _ r))
  rw [(star_count b q (card_pos.mp (by omega))).2,(inserted i).2]
  omega

theorem minimum_three {F : Finset (Finset V)} {w : Finset V → ℕ}
    (p : Pairs F) (d : Dense F 5) (l : Lower w F k)
    (m : mass w F < 6*k) :
    ∃ E : Finset (Finset V), ∃ u, Pairs E ∧ Tight E 5 ∧ Lower u E k ∧ mass u E < 6*k ∧
      ∀ x ∈ nodes E, 3 ≤ inc E x := by
  obtain ⟨H,i,t⟩ := select_tight p d
  have v := mass_le w i
  by_cases r : ∀ x ∈ nodes H, 3 ≤ inc H x
  · exact ⟨H,w,p.sub i,t,l.sub i,by omega,r⟩
  push Not at r
  obtain ⟨x,j,b⟩ := r
  have := t.low _ j
  obtain ⟨J,f,u,a,g,q,z⟩ := reduce_degree (p.sub i) t (l.sub i) (by omega)
    (show inc H x = 2 by omega)
  exact minimum_three u a g (by omega)
termination_by #(nodes F)
decreasing_by exact z.trans_le (card_le_card (nodes_sub i))

#print axioms no_three
#print axioms reduce_degree
#print axioms minimum_three
end Bounds614.Six
