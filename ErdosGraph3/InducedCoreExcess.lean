import ErdosGraph3.InducedCoreForest
import ErdosGraph3.InducedCoreVolume

/-!
# Nearly all of the complement edges lie in the central set

The contraction has at most 649 more edges than exterior
vertices. For k ≥ 3000, omitting even one of k+1 central
vertices would already be too costly.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

lemma excess_bound {S : Finset V} (h : Sparse G S (2*r))
    (b : #S + 36 ≤ 36*r) : #(edges G S) ≤ #S+648 := by
  rcases S.eq_empty_or_nonempty with t|i
  · have d := capacity G S
    rw [t,card_empty,show Nat.choose 0 2 = 0 by decide] at d
    rw [t]
    omega
  by_cases f : Floor G S 2
  · exact small_excess h f i b
  unfold Floor at f
  push Not at f
  obtain ⟨x,j,l⟩ := f
  have a := card_erase_add_one j
  have e := Bounds667.remove G j
  have t : Sparse G (S.erase x) (2*r) := fun _ u => h (u.trans (erase_subset _ _))
  have y := excess_bound t (by omega)
  omega
termination_by #S
decreasing_by exact card_erase_lt_of_mem j

theorem Remote.outside (g : Remote G A B (2*(k/16))) (p : 3000 ≤ k)
    (d : Disjoint A B) (i : A.Nonempty) (h : #B ≤ 2*k+323) :
    #(edges G (A ∪ B)) ≤ #(edges G A)+#B+649 := by
  obtain ⟨z,j⟩ := i
  have x := Finset.disjoint_left.mp d j
  have w := excess_bound (g.sparse d x) (by rw [card_insert_of_notMem x]; omega)
  rw [card_insert_of_notMem x] at w
  rw [g.count (by omega) d x]
  omega

def target (n k : ℕ) := (k+1).choose 2 + (n-(k+1))

lemma tight (p : 3000 ≤ k) (a : c ≤ k+1) (d : c ≤ n)
    (e : target n k ≤ c.choose 2+(n-c)+649) : c = k+1 := by
  by_contra h
  have u := clique_loss a
  have v := Nat.mul_le_mul_right (k+1-c) p
  unfold target at e
  omega

#print axioms excess_bound
#print axioms Remote.outside
#print axioms tight
end Bounds614
