import ErdosGraph3.EvenScaleFactor

/-!
# Transfer along all primes

The prime interval theorem lets the field size approach
the optimal value from below at every large order.
-/

noncomputable section
namespace Bounds572
open Filter Real
open scoped Classical

open scoped Topology
variable {p q k m n a b : ℕ} {c x y : ℝ}

lemma fits (u : 0 < a) (v : 0 < k) (h : (p:ℝ) < scale a k*(n:ℝ)^((k:ℝ)⁻¹)) :
    a*p^k ≤ n := by
  have g := pow_le_pow_left₀ (Nat.cast_nonneg _) h.le k
  rw [mul_pow,scale_exact _ v,rpow_inv_natCast_pow (by positivity) v.ne'] at g
  have d := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg a)
  rw [mul_inv_cancel_left₀ (by positivity)] at d
  exact_mod_cast d

lemma converted (w : 0 < x) (i : c < b*x^m)
    (j : x*(n:ℝ)^((k:ℝ)⁻¹) < p) :
    c*(n:ℝ)^((m:ℝ)/k) ≤ (b:ℝ)*p^m := by
  have h := pow_le_pow_left₀ (by positivity) j.le m
  rw [mul_pow] at h
  rw [div_eq_mul_inv,mul_comm (m:ℝ),rpow_mul_natCast (by positivity)]
  refine (mul_le_mul_of_nonneg_right i.le (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem powers {G : ℕ → ℕ} (u : 0 < a) (v : 0 < k)
    (w : ∀ p : ℕ, p.Prime → ∀ n, a*p^k ≤ n → b*p^m ≤ G n)
    (h : c < factor a b k m) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^((m:ℝ)/k) ≤ (G n:ℝ) := by
  obtain ⟨x,t,l,s⟩ := ratio u h
  have g : Tendsto (fun n : ℕ => (n:ℝ)^((k:ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0:ℝ) < (k:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop
  filter_upwards [g.eventually (Bounds766.PrimeWindow.primes_in_interval (by decide : 0 < 1)
    (by decide : Nat.Coprime 1 1) t l)] with n i
  obtain ⟨p,z,_,y,j⟩ := i
  exact (converted t s y).trans (by exact_mod_cast w p z n (fits u v j))

#print axioms fits
#print axioms converted
#print axioms powers
end Bounds572
