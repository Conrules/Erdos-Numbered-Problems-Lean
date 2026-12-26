import ErdosGraph3.SchutteBranch
import ErdosGraph3.SchutteUniform

/-!
# Extending a simultaneous estimate

Start with a real lower bound at depth k. The remaining steps are
verified with paired products and then by the doubling argument.
-/

namespace Bounds902.Sample
open Bounds902.Uniform

theorem tail_bound {M d c q t0 u v n k a : ℕ} {xs : List ℕ} {A : ℝ}
    (hk : 0 < k) (ha : (a:ℝ) = d*A)
    (low : ∀ {V : Type} [Fintype V] {G : V → V → Prop}, Good G n →
      Fintype.card V ≤ n*2^n → FloorAt G n k A)
    (start : Setup M d c q t0 u v k (2*M*a) xs)
    (path : chain M d c (2*M*a) xs = true)
    (large : 2*M*t0 ≤ n) :
    u*n*2^n ≤ v*f n := by
  refine bound_from hk ?_ start path large
  intro V _ G T cap r t hr small U hU
  have h := low T cap (R := preds G U) ⟨U,by omega,rfl⟩
  have g : (a:ℝ)*n ≤ d*((preds G U).card:ℝ) := by
    rw [ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
  have y : a*n ≤ d*(preds G U).card := by exact_mod_cast g
  calc
    _ = a*(M*(2*(t-1))) := by ring
    _ ≤ a*(M*(2*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)))
    _ ≤ _ := (Nat.mul_le_mul_left _ small).trans y

#print axioms tail_bound
end Bounds902.Sample
