import ErdosGraph3.TreeBushCover

/-!
# Small binary volumes are subexponential

A weighted binomial sum supplies a uniform estimate for all
radii below a small fixed fraction of the depth. Only positivity
of the desired exponential rate is needed.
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
variable {α β δ ε t : ℝ}

theorem tilt_volume (a : 0 < t) (b : t ≤ 1) (g : h ≤ n) :
    (volume n h:ℝ)*t^h ≤ (t+1)^n := by
  rw [volume,Nat.cast_sum,sum_mul,add_pow]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.succ_le_succ g)) (fun _ _ _ => by positivity))
  apply sum_le_sum
  intro j i
  rw [one_pow,mul_one,mul_comm]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one a.le b (Nat.le_of_lt_succ (mem_range.mp i))) (by positivity)

lemma log_volume (a : 0 < t) (b : t ≤ 1) (g : h ≤ n) :
    log (volume n h) ≤ t*n - h*log t := by
  have p : 0 < volume n h := volume_pos n h
  have u := log_le_log (by positivity) (tilt_volume a b g)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at u
  linarith only [u,mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
    (by positivity : 0 < t+1)) (Nat.cast_nonneg (α := ℝ) n)]

theorem small_volume (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n h : ℕ, (h:ℝ) ≤ δ*n → log (volume n h) ≤ ε*n := by
  let t := min (1/2) (ε/2)
  have a : 0 < t := lt_min (by norm_num) (half_pos p)
  have b : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have l : log t ≤ 0 := log_nonpos a.le b
  have f : 0 < 1-log t := by linarith
  refine ⟨t/(1-log t),div_pos a f,?_⟩
  intro n h i
  have u : (h:ℝ)*(1-log t) ≤ t*n := by
    rwa [div_mul_eq_mul_div,le_div_iff₀ f] at i
  have j : (h:ℝ) ≤ n := by
    linarith only [u,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) h) l,
      mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α := ℝ) n)]
  have v : t ≤ ε/2 := min_le_right _ _
  linarith only [log_volume a b (Nat.cast_le.mp j),u,Nat.cast_nonneg (α := ℝ) h,
    mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) n)]

#print axioms tilt_volume
#print axioms log_volume
#print axioms small_volume
end Bounds564
