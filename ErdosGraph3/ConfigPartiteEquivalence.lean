import ErdosGraph3.ConfigPartiteSandwich
import ErdosGraph3.NormPairThree

/-!
# Equivalent exponent statements

Erdős 1158 for a given pair (r,q) is equivalent to its
configuration counterpart at parameters (r,rq,q^r).
The constant lost in extracting a partite family is absorbed
by half the tolerance in the exponent.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

def proposed (r q : ℕ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  (n:ℝ)^(target r q - ε) ≤ (boxNumber n r q:ℝ)

def configuration (r q : ℕ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  (n:ℝ)^(target r q - ε) ≤ (ex n r (r*q) (q^r):ℝ)

theorem equivalent (p : 0 < r) (w : 0 < q) : proposed r q ↔ configuration r q := by
  constructor
  · intro h ε u
    have g : Tendsto (fun n : ℕ => (n:ℝ)^(ε/2)) atTop atTop :=
      (tendsto_rpow_atTop (half_pos u)).comp tendsto_natCast_atTop_atTop
    filter_upwards [h _ (half_pos u),g.eventually (eventually_ge_atTop ((r:ℝ)^r)),
      eventually_gt_atTop 0] with n b j e
    have y := (sandwich p w n).1
    have k := (Nat.cast_le (α := ℝ)).mpr y
    push_cast at k
    have a := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (boxNumber n r q))
      (by exact_mod_cast Nat.factorial_pos r : (1:ℝ) ≤ r.factorial)).trans k
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (n:ℝ)^(ε/2))
    rw [← Real.rpow_add (by positivity),show target r q - ε + ε/2 = target r q - ε/2 by ring,
      mul_comm (ex n r (r*q) (q^r):ℝ)]
    exact b.trans (a.trans (mul_le_mul_of_nonneg_right j (by positivity)))
  · intro h ε u
    filter_upwards [h ε u] with n b
    exact b.trans (Nat.cast_le.mpr (sandwich p w n).2)

theorem two : configuration 2 2 :=
  (equivalent (by decide) (by decide)).mp (fun _ ε => Bounds714.erdos_1158_two_two ε)

theorem three : configuration 2 3 :=
  (equivalent (by decide) (by decide)).mp (fun _ ε => Bounds714.Norm.erdos_1158_two_three ε)

#print axioms equivalent
#print axioms two
#print axioms three
end Bounds1157.Partite
