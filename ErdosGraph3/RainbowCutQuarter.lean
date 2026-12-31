import ErdosGraph3.RainbowCutGraph

/-!
# Erdős 810. At most a quarter of n squared edges

This improves the earlier 0.29165 bound. The same
asymptotic upper bound holds with any fixed linear
multiple of n colours. In particular every positive
answer to Problem 810 must have coefficient at most 1/4.
-/

noncomputable section
namespace Bounds810.Cuts
open Finset SimpleGraph Filter
open scoped Classical

variable {ε : ℝ}

theorem linear_palette (p : 0 < ε) (k : ℕ) (q : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n))
      (c : Fin n → Fin n → Fin (k*n)), Rainbow G c →
      (G.edgeSet.ncard:ℝ) ≤ (1/4 + ε)*n^2 := by
  have h : (0:ℝ) < k := by exact_mod_cast (show 0 < k from q)
  have a := rainbow_cut (show 0 < 4*ε/(k:ℝ)^2 by positivity)
  filter_upwards [a] with n hn
  intro G c r
  have w := hn (k*n) (Nat.le_mul_of_pos_left n q) G c r univ univ
  rw [weight,cell_count,card_univ,Fintype.card_fin] at w
  push_cast at w
  rw [mul_pow,← mul_assoc (4*ε/(k:ℝ)^2),div_mul_cancel₀ _ (by positivity)] at w
  linarith only [w]

theorem quarter (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      Rainbow G c → (G.edgeSet.ncard:ℝ) ≤ (1/4 + ε)*n^2 := by
  filter_upwards [linear_palette p 1 le_rfl] with n h
  rw [one_mul] at h
  exact h

theorem necessary {d : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      d*(n:ℝ)^2 ≤ (G.edgeSet.ncard:ℝ) ∧ Rainbow G c) : d ≤ 1/4 := by
  by_contra! k
  have p : 0 < (d-1/4)/2 := by linarith
  obtain ⟨n,⟨G,c,a,r⟩,u,b⟩ :=
    (h.and_eventually ((quarter p).and (eventually_ge_atTop 1))).exists
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n from b)
  linarith only [a,u G c r,mul_lt_mul_of_pos_right k (pow_pos pos 2)]

#print axioms linear_palette
#print axioms quarter
#print axioms necessary
end Bounds810.Cuts
