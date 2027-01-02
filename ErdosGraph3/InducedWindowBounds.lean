import ErdosGraph3.InducedWindowThreshold

/-!
# Exact values up to the next obstruction

A fourth extra edge in the complement requires 4n+8 ≥ 13k.
We also bound the excess by four when 11n+33 < 38k, and by five
through 2n ≤ 7k.
-/

noncomputable section
namespace Bounds614.Window
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Cycles
variable {F H' : Finset (Finset V)}

theorem fourth_barrier (g : Avoids G S k) (p : 3000 ≤ k) (h : 4*#S+8 < 13*k) :
    #(edges G S) ≤ target (#S) k + 3 := by
  by_contra! a
  obtain ⟨z,F,d,t,l,b⟩ := threshold (r:=3) g p (by omega) (by omega)
  have := rank_four d ⟨t.active,t.size.ge⟩ l (H:=F) (fun _ j => j.sub)
  omega

theorem fifth_barrier (g : Avoids G S k) (p : 3000 ≤ k) (h : 11*#S+33 < 38*k) :
    #(edges G S) ≤ target (#S) k + 4 := by
  by_contra! a
  obtain ⟨z,F,d,t,l,b⟩ := threshold (r:=4) g p (by omega) (by omega)
  have := rank_five d ⟨t.active,t.size.ge⟩ l (H:=F) (fun _ j => j.sub)
  omega

theorem sixth_barrier (g : Avoids G S k) (p : 3000 ≤ k) (h : 2*#S ≤ 7*k) :
    #(edges G S) ≤ target (#S) k + 5 := by
  by_contra! a
  obtain ⟨z,F,d,t,l,b⟩ := threshold (r:=5) g p h (by omega)
  have := rank_six d ⟨t.active,t.size.ge⟩ l (H:=F) (fun _ j => j.sub)
  omega

theorem extended (p : 3000 ≤ k) (u : 4*n+8 < 13*k) :
    IsLeast (Orders n k) (Subdivision.answer n k) := by
  by_cases b : n ≤ 3*k
  · exact Subdivision.through_three p b
  have a := Subdivision.tetra_witness (k:=k) (n:=n) (by omega) (by omega)
  have c : Subdivision.bonus n k = 3 := by
    unfold Subdivision.bonus
    split_ifs <;> omega
  rw [Subdivision.answer,c]
  apply Assembly.minimal a
  intro G v
  simpa using fourth_barrier v p (by simpa)

#print axioms fourth_barrier
#print axioms fifth_barrier
#print axioms sixth_barrier
#print axioms extended
end Bounds614.Window
