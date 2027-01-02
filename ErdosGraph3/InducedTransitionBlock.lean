import ErdosGraph3.InducedFansRange
import ErdosGraph3.InducedWideStability

/-!
# Setting aside a small part of a dense subgraph

Keep a reservoir with low total ambient degree. It will be
available to adjust the order without spending a large share
of the edges in the edge bound.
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

/-- Fit b disjoint blocks of size l. One can have weight at most
one b-th of the total. This does not require a linear order on V. -/
lemma block (w : V → ℕ) (b : ℕ) (h : (b+1)*l ≤ #A) :
    ∃ X ⊆ A, #X = l ∧ (b+1)*(∑ x ∈ X, w x) ≤ ∑ x ∈ A, w x := by
  induction b generalizing A with
  | zero =>
    obtain ⟨X,i,j⟩ := exists_subset_card_eq (s:=A) (show l ≤ #A by simpa using h)
    exact ⟨X,i,j,by simpa using sum_le_sum_of_subset (f:=w) i⟩
  | succ b ih =>
    rw [add_mul,one_mul] at h
    obtain ⟨X,i,j⟩ := exists_subset_card_eq (s:=A) (show l ≤ #A by omega)
    have c := card_sdiff_add_card_eq_card i
    obtain ⟨Y,p,q,t⟩ := ih (A:=A \ X) (by omega)
    have e := sum_sdiff i (f:=w)
    by_cases a : ∑ x ∈ X, w x ≤ ∑ x ∈ Y, w x
    · refine ⟨X,i,j,?_⟩
      rw [add_mul,one_mul]
      have := Nat.mul_le_mul_left (b+1) a
      omega
    exact ⟨Y,p.trans sdiff_subset,q,by rw [add_mul,one_mul]; omega⟩

theorem light (f : Floor G A (2*t*l+2)) (j : A.Nonempty)
    (i : A ⊆ S) (v : 0 < t) :
    ∃ X ⊆ A, #X = l ∧ t*(∑ x ∈ X, deg G S x) ≤ #(edges G S) := by
  obtain ⟨y,m⟩ := j
  have a := deg_add G m
  have q := f y m
  have w : (2*t-1+1)*l ≤ #A := by rw [Nat.sub_add_cancel (by omega)]; omega
  obtain ⟨X,p,b,c⟩ := block (deg G S) _ w
  refine ⟨X,p,b,?_⟩
  have e := c.trans (sum_le_sum_of_subset i)
  rw [handshake,Nat.sub_add_cancel (by omega),mul_assoc] at e
  omega

#print axioms block
#print axioms light
end Bounds614.Scale
