import ErdosGraph3.SixPrimeWeight

/-!
# Elementary estimates for the factorial ratio

Integral-size error bounds follow by induction from the
tangent-line estimate for log. No asymptotic prime number
theorem is assumed.
-/

noncomputable section
namespace Bounds766.Interval
open Finset Real Chebyshev Filter
open ArithmeticFunction hiding log id
open scoped Classical

variable {m n d N : ℕ}

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (log y - log x)*x ≤ y - x := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have v := (le_div_iff₀ hx).mp (le_sub_iff_add_le.mp h)
  linarith only [v]

def mainTerm (x : ℝ) := x*log x-x

theorem elementary (hn : 0 < n) :
    mainTerm n ≤ L n ∧ L n ≤ mainTerm n + 1 + log n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [mainTerm,L]
  | succ n hn ih =>
    have np : 0 < (n:ℝ) := by exact_mod_cast hn
    have vp : 0 < (n:ℝ)+1 := by linarith
    rw [L_succ,Nat.cast_add,Nat.cast_one]
    unfold mainTerm at ih ⊢
    constructor
    · linarith only [ih.1, tangent np vp]
    linarith only [ih.2,tangent vp np]

def slope : ℝ := 30*log 30 - 15*log 15 - 10*log 10 - 6*log 6

lemma expand (a : ℝ) (pa : 0 < a) {x : ℝ} (px : 0 < x) :
    mainTerm (a*x) = a*mainTerm x + a*x*log a := by
  unfold mainTerm
  rw [log_mul pa.ne' px.ne']
  ring

lemma main_eq {x : ℝ} (px : 0 < x) :
    mainTerm (30*x) + mainTerm x - mainTerm (15*x) - mainTerm (10*x) -
      mainTerm (6*x) = slope*x := by
  rw [expand 30 (by norm_num) px, expand 15 (by norm_num) px,
      expand 10 (by norm_num) px,expand 6 (by norm_num) px]
  unfold slope
  ring

lemma within {k : ℕ} (pk : 0 < k) (km : k ≤ 30*m) :
    mainTerm k ≤ L k ∧ L k ≤ mainTerm k + (1 + log (30*m:ℕ)) := by
  obtain ⟨a,b⟩ := elementary pk
  have h := Real.log_le_log (by positivity : 0 < (k:ℝ)) (Nat.cast_le.mpr km)
  exact ⟨a,by linarith only [b,h]⟩

theorem q_growth (pm : 0 < m) :
    slope*m - 3*(1 + log (30*m:ℕ)) ≤ Q m ∧ Q m ≤ slope*m + 2*(1 + log (30*m:ℕ)) := by
  have h₁ := within (m := m) (k := 30*m) (by omega) (by omega)
  have h₂ := within (m := m) (k := m) (by omega) (by omega)
  have h₃ := within (m := m) (k := 15*m) (by omega) (by omega)
  have h₄ := within (m := m) (k := 10*m) (by omega) (by omega)
  have h₅ := within (m := m) (k := 6*m) (by omega) (by omega)
  have h := main_eq (show 0 < (m:ℝ) by positivity)
  unfold Q
  push_cast at h₁ h₂ h₃ h₄ h₅ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h]

#print axioms elementary
#print axioms main_eq
#print axioms q_growth
end Bounds766.Interval
