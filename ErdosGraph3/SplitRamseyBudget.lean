import ErdosGraph3.SplitRamseyRadius

/-!
# Dyadic budget and schedule

The global parameter t is allowed to exceed the minimum specified
in the splitting assertion. This absorbs fixed constants without
putting any dependence on the ambient number of vertices into the
schedule. The active error and the last pair bound share a budget.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {i j p n q t C : ℕ} {D H R : ℝ}

structure Ready (C p n t : ℕ) : Prop where
  len : n = 2^(p+1)
  npos : 3 ≤ n
  tpos : 100 ≤ t
  larger : n ≤ t
  steps : p ≤ t
  wide : width C ≤ t
  classes : (100*n*n^p)^10 ≤ t
  slack : (n+1)^p ≤ t

lemma Ready.big (u : Ready C p n t) : 100 ≤ depth C n t p := by
  have l : (100:ℝ) ≤ t := by exact_mod_cast u.tpos
  exact l.trans (depth_t (by have := u.npos; omega) (by have := u.tpos; omega))

lemma Ready.tBound (u : Ready C p n t) : (t:ℝ) ≤ depth C n t p :=
  depth_t (by have := u.npos; omega) (by have := u.tpos; omega)

lemma Ready.step (u : Ready C p n t) (i : ℕ) :
    let D := depth C n t p
    radius C D i + changeCost C t D (height C t D) (radius C D p) (radius C D i) ≤
      radius C D (i+1) :=
  radius_step u.big u.tBound ((Nat.cast_le.mpr u.steps).trans u.tBound)
    ((Nat.cast_le.mpr u.wide).trans u.tBound) i

lemma Ready.error (u : Ready C p n t) (i : ℕ) (l : i < p) :
    depth C n t i + ((2:ℝ)^(i+1))^2 * cap C t (depth C n t p) + log 2 ≤
      height C t (depth C n t p) := by
  have e : (2:ℝ)^(i+1) ≤ t := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show i+1 ≤ p+1 by omega)).trans (u.len ▸ u.larger : 2^(p+1) ≤ t)
  have d := u.big
  have h : 0 ≤ cap C t (depth C n t p) := by unfold cap; positivity
  unfold height
  rw [add_comm ((t:ℝ)^2 * _)]
  exact add_le_add (add_le_add (depth_incr (by have := u.npos; omega) l.le)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e 2) h)) le_rfl

def Ready.plan (u : Ready C p n t) : Plan p (cap C t (depth C n t p)) where
  radius := radius C (depth C n t p)
  depth := depth C n t
  added i := extra C n t (depth C n t i)
  shift i := changeCost C t (depth C n t p) (height C t (depth C n t p))
    (radius C (depth C n t p) p) (radius C (depth C n t p) i)
  H := height C t (depth C n t p)
  δ := err t
  cap := by have := u.big; unfold cap; positivity
  nonneg := err_pos t
  start := start_bound (by have := u.npos; omega) u.tpos
  cost i _ := by
    have a := u.tpos
    exact le_trans (b := (t:ℝ)) (by exact_mod_cast (show 1 ≤ t by omega))
      (depth_t (by have := u.npos; omega) (by omega))
  laws i _ := radius_one _ _ (by linarith only [u.big])
  pos i _ := by unfold extra depth; positivity
  law_step i _ := u.step i
  weight_step i _ := depth_step (by have := u.npos; omega) (by have := u.tpos; omega)
  error_step := u.error

theorem Ready.small (u : Ready C p n t) : (n+1:ℝ)^p * err t ≤ 1/4 := by
  have a : (100:ℝ) ≤ t := by exact_mod_cast u.tpos
  have v : (n+1:ℝ)^p ≤ t := by exact_mod_cast u.slack
  have j : 1 ≤ 100*(t:ℝ) := by linarith only [a]
  have e : 100*(t:ℝ) ≤ (100*(t:ℝ))^100 := by
    simpa using pow_le_pow_right₀ j (show 1 ≤ 100 by decide)
  rw [err,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  linarith only [e,v,a]

theorem Ready.schedule (u : Ready C p n t) :
    Schedule C p n (n^p) t (depth C n t p) (height C t (depth C n t p))
      (radius C (depth C n t p) p) u.plan := by
  have b : 1 ≤ depth C n t p := by linarith only [u.big]
  exact ⟨u.len,le_rfl,u.classes,fun _ e => depth_incr (by have := u.npos; omega) e,
    fun _ e => radius_le C b e,rfl,b.trans (height_le C t b),
    fun _ _ => rfl,fun _ _ => rfl,rfl,u.small⟩

#print axioms Ready.small
#print axioms Ready.schedule
end Bounds562.Split
