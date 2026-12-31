import ErdosGraph3.ErdosRadoIterate

/-!
# Reduction of all higher uniformities to triples

In the iterated-log comparison, only the first step from triples
to quadruples incurs a persistent loss. The bound log 3 plus an
arbitrarily small error works for each fixed higher uniformity.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

open Filter Real Topology
variable {i j k m n r : ℕ} {x y a b d : ℝ}

lemma third (p : 0 < r) :
    ∀ᶠ k in atTop, log^[3] (R (r+1) k) ≤ log^[2] (R r k) + log r := by
  filter_upwards [(grow (r+1) 2).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop r] with k i j
  have h : 0 < (r:ℝ) := by exact_mod_cast p
  have g := log_le_log i (second p j)
  rw [log_mul h.ne' (positive r (by omega)).ne',add_comm (log r)] at g
  exact g

theorem flatten (p : 4 ≤ r) (e : 0 < a) :
    ∀ᶠ k in atTop, L (r+1) k ≤ L r k + a := by
  have h := smooth_many (grow (r+1) 3) (grow r 2) (third (by omega : 0 < r)) e (r-4)
  filter_upwards [h] with k u
  unfold L
  rw [show r+1-1 = (r-4+1)+3 by omega,show r-1 = (r-4+1)+2 by omega,
    Function.iterate_add_apply,Function.iterate_add_apply]
  exact u

theorem transfer (p : 3 ≤ r) (e : 0 < a) :
    ∀ᶠ k in atTop, L r k ≤ L 3 k + log 3 + a := by
  rcases p.eq_or_lt with v|v
  · subst r
    exact Eventually.of_forall fun k => by linarith [log_nonneg (show (1:ℝ) ≤ 3 by norm_num)]
  replace v : 4 ≤ r := v
  induction r,v using Nat.le_induction generalizing a with
  | base =>
    filter_upwards [third (by decide : 0 < 3)] with k i
    norm_num at i
    exact le_trans i (le_add_of_nonneg_right e.le)
  | succ r j ih =>
    filter_upwards [flatten j (half_pos e),ih (by omega) (half_pos e)] with k u h
    linarith only [u,h]

#print axioms third
#print axioms flatten
#print axioms transfer
end Bounds562.Rado
