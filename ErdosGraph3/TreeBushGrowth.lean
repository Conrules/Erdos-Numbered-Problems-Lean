import ErdosGraph3.TreeBushBound
import ErdosGraph3.ErdosRadoLog

/-!
# Growth on arbitrary finite binary trees

For any such tree avoiding a monochromatic (k+1)-set the
logarithm of its number of leaves is little-o of k³. The estimate
is uniform in the choice of node labels and the shape of the tree.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i j d : ℕ} {x y p : V}

open Profile Real

open Filter

lemma rank_le (p : 0 < k) :
    (rank k:ℝ) ≤ (k:ℝ)^2 / (1+2*log k)^(1/100000:ℝ) := by
  rw [←diagonal p]
  exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (weight_pos k k).le)

lemma graph_upper (p : 0 < k) : log (Bounds562.R 2 k) ≤ 2*k := by
  refine (Bounds562.Rado.pair_log p).trans ?_
  have e : log 4 ≤ 2 := by
    have h : log (4:ℝ) = log 2 + log 2 := by rw [←log_mul (by norm_num) (by norm_num)];norm_num
    linarith only [h,half_log.2]
  have q : (1:ℝ) ≤ k := by exact_mod_cast p
  linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr q)]

theorem Bush.log_size (w : Bush e c S) (g : ¬Has c S (k+1)) (p : 2 ≤ k) :
    log #S ≤ 2*(k:ℝ)^3 * (1/(1+2*log k)^(1/100000:ℝ)) := by
  have q : 0 < k := by omega
  have s := card_pos.mpr w.ne
  have u := log_le_log (by positivity : (0:ℝ) < #S)
    (Nat.cast_le.mpr (w.order g p))
  rw [Nat.cast_pow,log_pow] at u
  refine u.trans (le_trans (mul_le_mul_of_nonneg_left (graph_upper q) (by positivity)) ?_)
  refine le_trans (mul_le_mul_of_nonneg_right (rank_le q) (by positivity)) ?_
  exact le_of_eq (by ring)

theorem subcubic {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ {V I : Type} [DecidableEq V] {e : V → V → I}
      {c : Finset V → Bool} {S : Finset V}, Bush e c S → ε*(k:ℝ)^3 ≤ log #S → Has c S (k+1) := by
  filter_upwards [rate.eventually (gt_mem_nhds (half_pos p)),
    eventually_ge_atTop (2:ℕ)] with k i j
  intro V I d e c S w l
  by_contra h
  have a : 0 < k := by omega
  have t := mul_lt_mul_of_pos_left i (show 0 < 2*(k:ℝ)^3 by positivity)
  linarith only [l,w.log_size h j,t]

#print axioms rank_le
#print axioms Bush.log_size
#print axioms subcubic
end Bounds564
