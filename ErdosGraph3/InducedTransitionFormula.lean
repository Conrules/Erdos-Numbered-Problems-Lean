import ErdosGraph3.InducedTransitionUpper

/-!
# Uniform estimate for the minimum edge count in Erdős 614

Compare the clique construction and the parity constructions.
Their maximum predicts the complementary edge count with
additive error O(k log n) even in the transition range.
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

lemma main_formula (s : k+1 ≤ n) (u : 2 ≤ k) :
    mainTerm n k = 2*n + max ((k-2)*(k+1)) n := by
  have a := twice (k+1)
  have y := Nat.sub_add_cancel s
  have z := Nat.sub_add_cancel u
  have e : 2*target n k = 2*n+(k-2)*(k+1) := by
    unfold target
    nlinarith [congrArg (·*(k+1)) z]
  unfold mainTerm
  rw [e]
  omega

theorem estimates (s : k+1 ≤ n) (a : n < 2^r) (p : Series.threshold r ≤ k+2) :
    mainTerm n k ≤ 2*omitted n k + 5 ∧
      2*omitted n k ≤ mainTerm n k + 2*degreeCut r*(k+1) := by
  have b : 0 < r := by
    by_contra! l
    rw [show r = 0 by omega,pow_zero] at a
    omega
  have q := (large b p).1
  have w : target n k ≤ omitted n k := Balls.realize_le (Assembly.base s)
  have v := Fans.erdos614_lower (k:=k) (n:=n) (by omega) (by omega)
  refine ⟨by unfold mainTerm; omega,?_⟩
  obtain ⟨G,g,e⟩ := Balls.extremal s
  have h : target (#(univ : Finset (Fin n))) k ≤ #(edges G univ) := by
    simpa only [e,card_univ,Fintype.card_fin] using w
  simpa only [e,card_univ,Fintype.card_fin] using
    upper g (by simpa using a) p (by simpa using s) h

/-- An explicit estimate uniform across n comparable to k².
The two branches switch at n=(k−2)(k+1). -/
theorem erdos614_transition (s : k+1 ≤ n) (a : n < 2^r) (p : Series.threshold r ≤ k+2) :
    ∃ m, IsLeast (Orders n k) m ∧
      2*n + max ((k-2)*(k+1)) n ≤ 2*(n.choose 2-m) + 5 ∧
      2*(n.choose 2-m) ≤ 2*n + max ((k-2)*(k+1)) n + (8192*(r+1)+4)*(k+1) := by
  refine ⟨_,Balls.feasible s,?_⟩
  have y := estimates s a p
  have z : 2 ≤ k := by unfold Series.threshold at p; nlinarith
  rw [main_formula s z,show 2*degreeCut r = 8192*(r+1)+4 by unfold degreeCut; ring] at y
  exact y

#print axioms main_formula
#print axioms estimates
#print axioms erdos614_transition
end Bounds614.Scale
