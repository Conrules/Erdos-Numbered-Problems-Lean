import ErdosGraph3.InducedSixContract

/-!
# Regularizing a set of rank six

Each split increases the number of vertices by one and preserves
minimum degree three. The handshake identity stops the process
at ten vertices.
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

lemma expand (p : Pairs F) (t : Tight F 5) (l : Lower w F k)
    (m : mass w F < 6*k) (g : ∀ z ∈ nodes F, 3 ≤ inc F z)
    (e : 4 ≤ inc F x) (a : y ∉ nodes F) :
    ∃ E : Finset (Finset V), ∃ u, Pairs E ∧ Tight E 5 ∧ Lower u E k ∧
      mass u E < 6*k ∧ (∀ z ∈ nodes E, 3 ≤ inc E z) ∧ #(nodes E) = #(nodes F)+1 := by
  obtain ⟨H,T,rfl,d,q,c,_⟩ := split_two p e
  rw [nodes_join,spoke_nodes _ (card_pos.mp (by omega)),mem_union,not_or] at a
  obtain ⟨b,j⟩ := a
  have v := moved_degrees d q c e g b
  obtain ⟨r,s⟩ := new_counts d q c b j
  have u : y ∉ insert x (insert x T) := by simpa using j
  have n := new_mass w b u (by rwa [erase_insert q])
  rw [erase_insert q] at n
  have i := card_pos.mpr t.active
  have z := t.size
  exact ⟨_,carry w x y,pair_union (p.sub subset_union_left) (spoke_pairs j),
    ⟨card_pos.mp (by omega),by omega,fun a h => le_trans (by decide) (v _ h)⟩,
    move_lower p l d b j,n.trans_lt m,v,s⟩

lemma ten (p : Pairs F) (t : Tight F 5) (g : ∀ z ∈ nodes F, 3 ≤ inc F z) :
    #(nodes F) ≤ 10 ∧ (∀ x, 4 ≤ inc F x → #(nodes F) < 10) := by
  have a := sum_le_sum g
  rw [sum_const,smul_eq_mul,count p,t.size] at a
  refine ⟨by omega,fun x e => ?_⟩
  have i : x ∈ nodes F := Cycles.pos.mp (by omega)
  have b := sum_lt_sum g ⟨x,i,e⟩
  rw [sum_const,smul_eq_mul,count p,t.size] at b
  omega

theorem regularize {F : Finset (Finset V)} {w : Finset V → ℕ}
    (p : Pairs F) (t : Tight F 5) (l : Lower w F k)
    (m : mass w F < 6*k) (g : ∀ z ∈ nodes F, 3 ≤ inc F z) (room : 10 ≤ #S) :
    ∃ E : Finset (Finset V), ∃ u, Pairs E ∧ Tight E 5 ∧ Lower u E k ∧
      mass u E < 6*k ∧ (∀ z ∈ nodes E, inc E z = 3) := by
  by_cases o : ∀ z ∈ nodes F, inc F z = 3
  · exact ⟨F,w,p,t,l,m,o⟩
  push Not at o
  obtain ⟨x,j,v⟩ := o
  have e : 4 ≤ inc F x := by have := g x j; omega
  have y := (ten p t g).2 x e
  have r : ¬ S ⊆ nodes F := fun a => by have := card_le_card a; omega
  obtain ⟨z,_,i⟩ := not_subset.mp r
  obtain ⟨E,u,b,d,a,n,f,h⟩ := expand p t l m g e i
  exact regularize b d a n f room
termination_by 10-#(nodes F)
decreasing_by omega

#print axioms expand
#print axioms ten
#print axioms regularize
end Bounds614.Six
