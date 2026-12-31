import ErdosGraph3.ShadowEffective

/-!
# Erdős 1178. The upper bound (1/18 + o(1)) n² in the (7,4) case

The constant is from Wu and Peng, December 2026,
https://doi.org/10.5281/zenodo.25067086 , Theorem 1.
Here we give a finite proof using uniform rectangle estimates
and a deterministic approximation of a signed triangle sum.
We also quantify two necessary conditions at near equality.
The conjectured o(n²) upper bound remains open.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

open Goodman Filter Bounds810.Cuts

variable {n t k : ℕ} {H : Finset (Finset (Fin n))}
  {η ε θ r δ : ℝ}

lemma large_enough (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 1 ≤ ε*n := by
  obtain ⟨N,u⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n b c
  exact ⟨c,by rw [mul_comm]; exact (div_le_iff₀ e).mp (u.le.trans (Nat.cast_le.mpr b))⟩

theorem upper (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), BES H →
      (#H:ℝ) ≤ (1/18 + ε)*(n:ℝ)^2 := by
  obtain ⟨t,p,η,q,w⟩ := choose_penalty e
  filter_upwards [small_cut q,large_enough e] with n a b
  intro H h
  have r := density h b.1 (fun _ s m => a (h.mono s) m) q.le p
  have v := mul_le_mul_of_nonneg_right b.2 (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  linarith only [r,v,mul_le_mul_of_nonneg_right w (sq_nonneg (n:ℝ)),
    mul_nonneg e.le (sq_nonneg (n:ℝ))]

theorem near_equality (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), BES H → Linear H →
      (1/18-ε/66)*(n:ℝ)^2 ≤ (#H:ℝ) →
      spread (graph H) + 3*deficit (graph H) ≤ ε*(n:ℝ)^3 := by
  have d : 0 < ε/66 := by positivity
  obtain ⟨t,p,η,q,w⟩ := choose_penalty d
  filter_upwards [small_cut q,large_enough d] with n a b
  intro H h m s
  have r := stability h m b.1 (a h m) q.le p
  have nn : 0 ≤ (n:ℝ) := by positivity
  have g : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from b.1)
  have f : (n:ℝ)*(n+2) - 18*#H ≤ 20*(ε/66)*(n:ℝ)^2 := by
    linarith only [s,mul_le_mul_of_nonneg_right b.2 nn]
  have u := mul_le_mul f (show (n:ℝ)+2 ≤ 3*n by linarith only [g]) (by positivity)
    (by positivity)
  linarith only [r,u,mul_le_mul_of_nonneg_right w (show (0:ℝ) ≤ (n:ℝ)^3 by positivity)]

#print axioms large_enough
#print axioms upper
#print axioms near_equality
end Bounds1178
