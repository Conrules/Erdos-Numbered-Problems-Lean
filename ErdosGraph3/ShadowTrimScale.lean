import ErdosGraph3.ShadowTrimUpper

/-!
# Tracking the leading coefficient after trimming

The explicit error after multiplication by r⁴ is of
order (k−3)(1+d)/(r−d), where d is the trimming loss.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

lemma shift {s t : ℝ} (p : 3 ≤ s) (q : 0 ≤ t) (m : t ≤ s) :
    (s+t)^4 * leading s ≤ 3/2 + (9+68*t)/s := by
  have i : 0 < s := by linarith
  have z : 0 ≤ leading s := by
    unfold leading
    have b : 0 < s-2 := by linarith
    have c : 0 < 3*s-5 := by linarith
    positivity
  have y : (s+t)^4 ≤ (1+15*t/s)*s^4 := by
    have v : 0 ≤ t*(s-t)*(11*s^2+5*s*t+t^2) :=
      mul_nonneg (mul_nonneg q (sub_nonneg.mpr m)) (by positivity)
    field_simp
    linarith only [v]
  have l : 9/s ≤ 3 := (div_le_iff₀ i).mpr (by linarith)
  calc
    _ ≤ (1+15*t/s)*s^4 * leading s := mul_le_mul_of_nonneg_right y z
    _ = s^4 * leading s + (15*t/s)*(s^4*leading s) := by ring
    _ ≤ 3/2+9/s + (15*t/s)*(9/2) := add_le_add (scale p)
      (mul_le_mul_of_nonneg_left (by linarith only [scale p,l]) (by positivity))
    _ ≤ _ := by field_simp; linarith only [q]

theorem uniform_bound (p : 4 ≤ k) (q : 2*loss k+3 ≤ r) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
      (r:ℝ)^4 * #H ≤ (((k:ℝ)-3)*(3/2+(9+68*loss k)/↑(r-loss k : ℕ))+ε)*(n:ℝ)^2 := by
  have i : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have a := shift (s := ↑(r-loss k : ℕ)) (t := loss k)
    (by exact_mod_cast (show 3 ≤ r-loss k by omega)) (by positivity)
    (by exact_mod_cast (show loss k ≤ r-loss k by omega))
  rw [← Nat.cast_add,Nat.sub_add_cancel (by omega : loss k ≤ r)] at a
  have y : 0 ≤ (k:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast (show 3 ≤ k by omega))
  filter_upwards [upper p (by omega : loss k+3 ≤ r)
    (by positivity : 0 < ε/(r:ℝ)^4)] with n w
  intro H b
  refine (mul_le_mul_of_nonneg_left (w H b) (by positivity : 0 ≤ (r:ℝ)^4)).trans ?_
  rw [← mul_assoc,mul_add,mul_div_cancel₀ _ (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left a y]

#print axioms shift
#print axioms uniform_bound
end Bounds1178.Trim
