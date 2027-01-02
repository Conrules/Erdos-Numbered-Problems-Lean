import ErdosGraph3.InducedFansCount
import ErdosGraph3.InducedFansParity

/-!
# Uniform constructions at density three halves

Use one hub for even k and two for odd k. A single extra
leaf handles the other parity of the ambient order.
-/

noncomputable section
namespace Bounds614.Fans
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Sum (inl inr)
variable {P Q : Finset U} {i' : U}

theorem witness (h : 1 ≤ k) (b : k%2 ≠ #({x,y} : Finset V)%2) (a : ℕ) :
    Assembly.Witness k (2*a + #({x,y} : Finset V))
      (3*a + (#({x,y} : Finset V)).choose 2) := by
  let P := (univ : Finset (Fin a))
  refine ⟨_,_,_,avoids P h b,?_,?_⟩
  · simp [card_disjSum,P,two_mul]
  simpa [P] using count (S:={x,y}) (x:=x) (y:=y) (by simp) (by simp) P

theorem even (h : 1 ≤ k) (b : k%2 = 0) (l : 1 ≤ n) :
    3*n ≤ 2*Balls.omitted n k + 3 + (n-1)%2 := by
  have w := witness (x:=false) (y:=false) h (by simp [b]) ((n-1)/2)
  simp only [insert_eq_of_mem (mem_singleton_self _),card_singleton,
    show (1:ℕ).choose 2 = 0 by decide] at w
  have q := Assembly.extend w (by omega) ((n-1)%2)
  rw [show 2*((n-1)/2)+1+(n-1)%2 = n by omega] at q
  have := Balls.realize_le q
  omega

theorem odd (h : 1 ≤ k) (b : k%2 = 1) (l : 2 ≤ n) :
    3*n ≤ 2*Balls.omitted n k + 4 + (n-2)%2 := by
  have w := witness (x:=false) (y:=true) h (by simp [b]) ((n-2)/2)
  simp at w
  have q := Assembly.extend w (by omega) ((n-2)%2)
  rw [show 2*((n-2)/2)+2+(n-2)%2 = n by omega] at q
  have := Balls.realize_le q
  omega

/-- Uniform lower bound on the number of missing edges. -/
theorem erdos614_lower (h : 1 ≤ k) (l : 2 ≤ n) : 3*n ≤ 2*Balls.omitted n k + 5 := by
  by_cases b : k%2 = 0
  · have := even h b (show 1 ≤ n by omega)
    omega
  have := odd h (by omega) l
  omega

#print axioms witness
#print axioms even
#print axioms odd
#print axioms erdos614_lower
end Bounds614.Fans
