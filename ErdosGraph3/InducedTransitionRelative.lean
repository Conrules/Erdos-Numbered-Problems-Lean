import ErdosGraph3.InducedTransitionFormula

/-!
# A relative error uniform in the ratio n to k squared

Compare twice the maximum number of missing edges with
2n + max(k²,n). The relative error is at most 1/(r+1).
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

def scale (n k : ℕ) := 2*n + max (k*k) n

lemma compare (s : k+1 ≤ n) (u : 2 ≤ k) :
    mainTerm n k ≤ scale n k ∧ scale n k ≤ mainTerm n k + k+2 ∧
      k*(k+1) ≤ scale n k := by
  rw [main_formula s u]
  unfold scale
  have y : (k-2)*(k+1)+k+2 = k*k := by
    nlinarith [congrArg (·*(k+1)) (Nat.sub_add_cancel u)]
  rw [mul_add k k 1,mul_one]
  omega

lemma budget (u : 0 < r) (p : Series.threshold r ≤ k+2) :
    (r+1)*(2*degreeCut r) ≤ k := by
  unfold degreeCut
  unfold Series.threshold at p
  nlinarith

theorem relative (s : k+1 ≤ n) (a : n < 2^r) (p : Series.threshold r ≤ k+2) :
    r*scale n k ≤ (r+1)*(2*omitted n k) ∧
      (r+1)*(2*omitted n k) ≤ (r+2)*scale n k := by
  have u : 0 < r := by
    by_contra! l
    rw [show r = 0 by omega,pow_zero] at a
    omega
  have h := (large u p).1
  obtain ⟨l,v⟩ := estimates s a p
  obtain ⟨c,d,e⟩ := compare s (by omega)
  let E := 2*degreeCut r*(k+1)
  have b : (r+1)*E ≤ scale n k := by
    unfold E
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (budget u p)).trans e
  have m : k+7 ≤ E := by unfold E degreeCut; nlinarith
  have x := Nat.mul_le_mul_left (r+1)
    (show scale n k ≤ 2*omitted n k+E by omega)
  have y := Nat.mul_le_mul_left (r+1)
    (show 2*omitted n k ≤ scale n k+E by unfold E; omega)
  rw [mul_add] at x y
  rw [add_mul r 1 (scale n k),one_mul] at x y
  rw [add_mul r 2 (scale n k)]
  omega

#print axioms compare
#print axioms budget
#print axioms relative
end Bounds614.Scale
