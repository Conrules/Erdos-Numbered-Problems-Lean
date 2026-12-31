import ErdosGraph3.ErdosRadoBound

/-!
# The first two logarithms in the upper recursion

Both logarithms are ordinary natural logarithms. Bound the second
one at uniformity r+1 by r times the first one at uniformity r.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

open Filter Real Topology
variable {i j k m n r : ℕ} {x y a b d : ℝ}

def L (r k : ℕ) := log^[r-1] (R r k)

lemma grow (r i : ℕ) : Tendsto (fun k => log^[i] (R r k)) atTop atTop := by
  induction i with
  | zero =>
    refine tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro k
    exact Nat.cast_le.mpr (size_le r k)
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    exact tendsto_log_atTop.comp ih

theorem L_top (r : ℕ) : Tendsto (L r) atTop atTop := grow r (r-1)

lemma positive (r : ℕ) (h : 1 < k) : 0 < log (R r k) := by
  apply log_pos
  exact_mod_cast h.trans_le (size_le r k)

theorem second (p : 0 < r) (h : r < k) :
    log (log (R (r+1) k)) ≤ r * log (R r k) := by
  have j : 0 < R (r+1) k := (p.trans h).trans_le (size_le _ _)
  have a := log_le_log (by positivity)
    (Nat.cast_le (α := ℝ) |>.mpr (target_mono (r := r+1) (Nat.le_succ k)))
  have w := log_le_log (positive (r+1) (by omega)) (a.trans (log_bound p h))
  rwa [log_pow] at w

lemma pair_log (p : 0 < k) : log (R 2 k) ≤ (k-1:ℝ)*log 4 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have a := (Nat.succ_pos i).trans_le (size_le 2 (i+1))
  have g : (R 2 (i+1):ℝ) ≤ (4:ℝ)^i := by exact_mod_cast graph i
  rw [Nat.cast_succ,add_sub_cancel_right,←log_pow]
  exact log_le_log (by positivity) g

theorem triple_log (p : 3 ≤ k) : L 3 k ≤ (2*log 4)*(k-1) := by
  have i := second (by decide : 0 < 2) p
  change log (log (R 3 k)) ≤ _
  push_cast at i
  linarith only [i,pair_log (show 0 < k by omega)]

#print axioms L_top
#print axioms second
#print axioms pair_log
#print axioms triple_log
end Bounds562.Rado
