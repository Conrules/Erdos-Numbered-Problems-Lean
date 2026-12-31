import ErdosGraph3.ShadowOneReduce

/-!
# Transferring any asymptotic bound at lower uniformity

The loss is o(n²) at each fixed r and k. We apply this
with s = r−1 and the angle bound for every r ≥ 4,
without any lower bound on r in terms of k.
-/

noncomputable section
namespace Bounds1178.Single
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Trim Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}
  {T R : Finset V → Finset V}

def LinearBound (r k : ℕ) (c : ℝ) := ∀ ⦃ε : ℝ⦄, 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H → IsLinear H →
    (#H:ℝ) ≤ (c+ε)*(n:ℝ)^2

def Bound (r k : ℕ) (c : ℝ) := ∀ ⦃ε : ℝ⦄, 0 < ε →
  ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
    (#H:ℝ) ≤ (c+ε)*(n:ℝ)^2

theorem transfer {s : ℕ} {c : ℝ} (p : 2 ≤ s) (q : s < r) (a : LinearBound s k c) :
    Bound r k c := by
  intro ε u
  have y : 0 < ε/2 := by positivity
  have d : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  obtain ⟨N,l⟩ := exists_nat_gt ((↑(k-1 : ℕ):ℝ) / ((r:ℝ)*(ε/2)))
  filter_upwards [a y,eventually_ge_atTop N] with n v m
  intro H h
  obtain ⟨J,z,b,w⟩ := reduce p q h
  rw [Fintype.card_fin] at w
  have t : (r:ℝ) * #H ≤ (r:ℝ) * #J + (↑(k-1 : ℕ):ℝ) * n := by exact_mod_cast w
  have g := (div_le_iff₀ (by positivity : 0 < (r:ℝ)*(ε/2))).mp
    (l.le.trans (Nat.cast_le.mpr m))
  apply (mul_le_mul_iff_right₀ d).mp
  linarith only [t,mul_le_mul_of_nonneg_left (v J b z) d.le,
    mul_le_mul_of_nonneg_right g (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem upper (p : 4 ≤ k) (q : 4 ≤ r) : Bound r k (Angles.density (↑(r-1 : ℕ)) k) := by
  exact transfer (by omega : 2 ≤ r-1) (by omega)
    (fun _ u => Angles.linear_upper (by omega : 3 ≤ r-1) p u)

theorem all_uniformities (p : 4 ≤ k) (q : 4 ≤ r) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
      (#H:ℝ) ≤ (Angles.density ((r:ℝ)-1) k + ε)*(n:ℝ)^2 := by
  have v := upper p q u
  rwa [Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_one] at v

#print axioms transfer
#print axioms upper
#print axioms all_uniformities
end Bounds1178.Single
