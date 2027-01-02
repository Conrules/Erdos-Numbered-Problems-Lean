import ErdosGraph3.InducedTransitionVolume

/-!
# Recovering a large dense set after the first bound

If the number of edges is at least both benchmarks, a small
subgraph of high minimum degree forces a much larger one.
We recover at least five sixths of k+1 up to rounding.
-/

noncomputable section
namespace Bounds614.Scale
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Bounds614.Balls (minimum omitted)
variable {R W : Finset V}

lemma large (u : 0 < r) (p : Series.threshold r ≤ k+2) :
    100000 ≤ k ∧ 48*(r+1) ≤ k := by
  unfold Series.threshold at p
  constructor <;> nlinarith

lemma size_control {e : ℕ} (p : 100000 ≤ k) (a : c ≤ k+1)
    (h : (k+1).choose 2+n ≤ e+k+1) (v : 3*n ≤ 2*e)
    (w : 62*e ≤ 64*m+65*n) (y : m ≤ (k+1).choose 2)
    (q : m ≤ c.choose 2 + 121*(k+1)) :
    n ≤ 2*k*k ∧ 6*(k+1-c) ≤ k := by
  have u := twice (k+1)
  have b : 28*n ≤ 64*(k+1).choose 2 := by omega
  constructor
  · nlinarith only [u,b,p]
  by_contra! g
  have j := Nat.mul_le_mul_left k g.le
  have z := clique_loss a
  nlinarith only [h,w,q,b,u,p,j,z,Nat.mul_le_mul_left k p]

def degreeCut (r : ℕ) := 4096*(r+1)+2

theorem cluster (g : Avoids G S k) (n : #S < 2^r)
    (p : 100000 ≤ k) (s : k+1 ≤ #S)
    (h : target (#S) k ≤ #(edges G S)) (v : 3*#S ≤ 2*#(edges G S))
    (i : A ⊆ S) (a : #A ≤ k+1) (j : A.Nonempty) (f : Floor G A (degreeCut r)) :
    #S ≤ 2*k*k ∧ ∃ X ⊆ S, #X ≤ k+1 ∧ 6*(k+1-#X) ≤ k ∧ Floor G X 121 := by
  have f' : Floor G A (2*32*(2*((r+1)*32))+2) := by
    convert f using 1
    unfold degreeCut
    ring
  obtain ⟨Y,u,d,q⟩ := coarse g n i a j f' (by decide)
  obtain ⟨X,l,w,b⟩ := select_core G Y 121
  have y := (capacity G Y).trans (Nat.choose_le_choose _ d)
  have x := capacity G X
  have c := (card_le_card l).trans d
  unfold target at h
  obtain ⟨o,t⟩ := size_control (c:=#X) (n:=#S) (e:=#(edges G S)) p c
    (by omega) v (by omega) y (by omega)
  exact ⟨o,X,l.trans u,c,t,w⟩

#print axioms large
#print axioms size_control
#print axioms cluster
end Bounds614.Scale
