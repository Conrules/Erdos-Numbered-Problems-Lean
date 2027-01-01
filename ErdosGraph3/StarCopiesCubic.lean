import ErdosGraph3.StarCopiesBalance

/-!
# A cubic tolerance with sharp exponent logarithmic in the list length at fixed nL

Whole-list upper tests with copies on at most n+1 positions
suffice for an error at most 16n³b on passing the individual
degree gates, outside an event of probability exp(-R).
The required H is explicit in price 1 n L b R.
-/

noncomputable section
namespace Bounds562.Star.Copies
open Finset Real Split
open scoped Classical

variable {V X Y : Type} [Fintype V] [Fintype X] [Fintype Y]
  {μ : Law V} {σ : Law X} {τ : Law Y}
  {a b c d e H L M R q δ η : ℝ} {k m n p : ℕ}

variable {I : Type} [Fintype I] [DecidableEq I] {E D : Finset I}
  {S : I → Law X} {F : I → X → V → ℝ}

theorem Suite.general (t : Suite μ S F n L b H) (h : 0 < q) (v : 0 < b) (l : b ≤ 1)
    (d : 0 < n) (k : n ≤ 2^m) (y : price q n L b R ≤ H) (e : radius q m b ≤ a) :
    pr (productLaw S) (exception μ (kernel F) (large μ F b) b a) ≤ exp (-R) := by
  have g : (univ : Finset I).card = n := card_univ.trans t.size
  have z := t.induct h v y (E := univ) (m := m) (by omega) (by omega)
  rw [g] at z
  have u := (t.upper v univ).trans (upper_small v l t.logcap y)
  have j := both_tails μ (productLaw S) (block F univ) (gate μ F univ b) (room h v.le m)
  refine le_trans (avg_mono _ (fun _ => zero_le_one) ?_)
    (j.trans ((add_le_add u z).trans (pay d R)))
  rintro x (r|⟨r,s⟩)
  · exact .inl r
  exact .inr ⟨fun i _ => r i,e.trans_lt s⟩

lemma cubic (m : ℕ) (k : (2:ℕ)^m ≤ 2*n) (v : 0 ≤ b) :
    radius 1 m b ≤ 16*(n:ℝ)^3*b := by
  have p : (2:ℝ)^m ≤ 2*n := by exact_mod_cast k
  have w : (4+(3:ℝ)/1)^m ≤ (2*n:ℝ)^3 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) p 3)
    rw [←pow_mul,mul_comm m, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact mul_le_mul_of_nonneg_right (by linarith only [w]) v

theorem Suite.cubic_bound (t : Suite μ S F n L b H) (v : 0 < b) (l : b ≤ 1)
    (d : 0 < n) (y : price 1 n L b R ≤ H) :
    pr (productLaw S) (exception μ (kernel F) (large μ F b) b (16*(n:ℝ)^3*b)) ≤ exp (-R) := by
  obtain ⟨j,k⟩ := pad_interval n d
  exact t.general zero_lt_one v l d j y (cubic _ k v.le)

#print axioms Suite.general
#print axioms Suite.cubic_bound
end Bounds562.Star.Copies
