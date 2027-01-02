import ErdosGraph3.InducedTransitionDichotomy

/-!
# The full-scale error after discarding the preliminary reservoir

Take the number of steps proportional to the forbidden order
divided by the logarithm of the ambient order. There is now
no cost for setting aside vertices.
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

lemma recover (i : Y ⊆ S) (d : #Y ≤ k+1) (p : 2 ≤ k) :
    #(edges G Y) + (#S-#Y) ≤ target (#S) k := by
  have a := capacity G Y
  have b := clique_loss d
  have j := Nat.mul_le_mul_right (k+1-#Y) p
  have := card_le_card i
  unfold target
  omega

lemma full (i : Y ⊆ S) (v : Y.Nonempty) (a : #Y ≤ k+1)
    (g : Remote G Y (S \ Y) (2*((r+1)*t))) (n : #S < 2^r) (p : 0 < t)
    (u : 2 ≤ k) :
    2*t*#(edges G S) ≤ 2*t*(target (#S) k+1)+#S := by
  have w := volume i v g n p
  have b := card_pos.mpr v
  have e := card_le_card i
  have d := Nat.mul_le_mul_left (2*t) (recover (G:=G) i a u)
  rw [add_mul,one_mul,mul_add,mul_one] at w
  rw [mul_add] at d
  rw [mul_add,mul_one]
  omega

lemma steps (b : 48*(r+1) ≤ k) :
    ∃ t : ℕ, 0 < t ∧ 12*(2*((r+1)*t)) ≤ k ∧ k ≤ 48*(r+1)*t := by
  let z := 24*(r+1)
  let t := k/z
  have j : 0 < z := by unfold z; omega
  have a : z*t ≤ k := Nat.mul_div_le _ _
  have v : k < z*t+z := by
    have m := Nat.mod_add_div k z
    have n := Nat.mod_lt k j
    unfold t
    omega
  have u : 2*z ≤ k := by unfold z; omega
  have p : 0 < t := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at v
    omega
  have w := Nat.mul_le_mul_left z (show 1 ≤ t by omega)
  rw [mul_one] at w
  refine ⟨t,p,?_,?_⟩
  · convert a using 1
    unfold z
    ring
  have q : k ≤ 2*(z*t) := by omega
  convert q using 1
  unfold z
  ring

#print axioms recover
#print axioms full
#print axioms steps
end Bounds614.Scale
