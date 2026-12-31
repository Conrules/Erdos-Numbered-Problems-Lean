import ErdosGraph3.ShadowTrimScale

/-!
# Erdős 1178: O(k/r⁴) without linearity when k grows slowly

For each ε > 0, the scaled coefficient is at most
(k−3)(3/2+ε) when r is sufficiently large relative to k.
In particular, k may be o(r). The threshold in n can
depend on both r and k. For fixed k the limiting upper
bound on r⁴ times the density is 3(k−3)/2.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

theorem varying_k (p : 4 ≤ k) (q : 2*loss k+3 ≤ r) (u : 0 < ε)
    (z : 9+68*(loss k:ℝ) ≤ ε/2*↑(r-loss k : ℕ)) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
      (r:ℝ)^4 * #H ≤ ((k:ℝ)-3)*(3/2+ε)*(n:ℝ)^2 := by
  have a : 0 < (↑(r-loss k : ℕ):ℝ) := by exact_mod_cast (show 0 < r-loss k by omega)
  have b : 0 < (k:ℝ)-3 := sub_pos.mpr (by exact_mod_cast (show 3 < k by omega))
  have g := (div_le_iff₀ a).mpr z
  filter_upwards [uniform_bound p q (by positivity : 0 < ((k:ℝ)-3)*(ε/2))] with n v
  intro H w
  refine (v H w).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left g b.le]

theorem large_r (p : 4 ≤ k) (u : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      AvoidsK r k H → (r:ℝ)^4 * #H ≤ (3/2*((k:ℝ)-3)+ε)*(n:ℝ)^2 := by
  have a : 0 < (k:ℝ)-3 := sub_pos.mpr (by exact_mod_cast (show 3 < k by omega))
  let δ := ε/((k:ℝ)-3)
  have b : 0 < δ := div_pos u a
  obtain ⟨N,l⟩ := exists_nat_gt ((9+68*(loss k:ℝ))/(δ/2))
  filter_upwards [eventually_ge_atTop (N+loss k),eventually_ge_atTop (2*loss k+3)]
    with r i j
  have t : (N:ℝ) ≤ ↑(r-loss k : ℕ) := Nat.cast_le.mpr (by omega)
  have g := (div_le_iff₀ (by positivity : 0 < δ/2)).mp (l.le.trans t)
  rw [mul_comm _ (δ/2)] at g
  have v := varying_k p j b g
  rw [mul_add ((k:ℝ)-3),mul_comm ((k:ℝ)-3) (3/2),show ((k:ℝ)-3)*δ = ε from mul_div_cancel₀ _ a.ne'] at v
  exact v

#print axioms varying_k
#print axioms large_r
end Bounds1178.Trim
