import ErdosGraph3.InducedWidePass

/-!
# A central set for orders up to five times the parameter

The three-pass estimate gives a central set missing at most 570
vertices of the desired size. Padding excludes small dense sets
next to this central set.
-/

noncomputable section
namespace Bounds614.Wide
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Window

lemma gap_bound (p : 3000 ≤ k) (l : n ≤ 5*k)
    (e : (k+1).choose 2 + 121*c ≤ c.choose 2 + 121*n) :
    k+1 ≤ c+570 := by
  by_contra! z
  have w : c+570 ≤ k := by omega
  have b : 812 ≤ k+c := by omega
  have v := Nat.mul_le_mul_left (k+c-812) w
  have r := Nat.sub_add_cancel b
  nlinarith only [p,e,l,twice c,twice (k+1),v,
    congrArg (fun t => t*k) r,congrArg (fun t => t*(c+570)) r]

theorem center (g : Avoids G S k) (h : #S ≤ 5*k) (p : 3000 ≤ k)
    (e : (k+1).choose 2 ≤ #(edges G S)) :
    ∃ C ⊆ S, #C ≤ k+1 ∧ k+1 ≤ #C+570 ∧
      ∃ T ⊆ C, 5*#T ≤ #C ∧ Sees G C T := by
  obtain ⟨C,i,d,j⟩ := select_core G S 121
  obtain ⟨T,u,b,w⟩ := three_pass d
  have l : #C ≤ k+1 := by
    by_contra! q
    have := card_le_card i
    obtain ⟨R,v,a,t⟩ := exists_subsuperset_card_eq u (by omega : #T ≤ k+2) q
    exact g (a.trans i) t (w.mono a v)
  have := capacity G C
  exact ⟨C,i,l,gap_bound p h (by omega),T,u,b,w⟩

theorem guarantee (g : Avoids G S k) (h : #S ≤ 5*k) (p : 3000 ≤ k)
    (e : (k+1).choose 2 ≤ #(edges G S)) :
    ∃ A ⊆ S, #A ≤ k+1 ∧ k+1 ≤ #A+570 ∧
      Remote G A (S \ A) (2*(11*(k/400))) := by
  obtain ⟨C,i,a,j,T,u,b,w⟩ := center g h p e
  obtain ⟨A,v,z,q,d⟩ := protected_core (r:=2*(11*(k/400))) g i a u w (by omega)
  exact ⟨A,v,q,by omega,d⟩

#print axioms gap_bound
#print axioms center
#print axioms guarantee
end Bounds614.Wide
