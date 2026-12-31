import ErdosGraph3.BicliqueLowerHost
import ErdosGraph3.BicliqueLocalDegrees

/-!
# An arithmetic test for finite lower bounds

An integer certificate supplies a lower bound for the number of
opposite edges with orientation. Restore the two incident stars.
-/

noncomputable section
namespace Bounds560.Lower
open Finset SimpleGraph Filter Real Bounds560.Local
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {x y : V}
  {k m n : ℕ} {a b c r t u z : ℝ}

variable {d l : ℕ}

def sufficient (n l : ℕ) : Prop :=
  2719 * n^2 * l^(n-1) ≤ 1000 * 2^(n^2-1) * ((n-1)!)^2

instance (n l : ℕ) : Decidable (sufficient n l) := by unfold sufficient;infer_instance

lemma checked (h : sufficient n l) :
    exp 1 * (n:ℝ)^2 * (l:ℝ)^(n-1) ≤ target n := by
  have f : 2719 * (n:ℝ)^2 * (l:ℝ)^(n-1) ≤ 1000 * 2^(n^2-1) * ((n-1)!:ℝ)^2 := by
    exact_mod_cast (show 2719 * n^2 * l^(n-1) ≤ 1000 * 2^(n^2-1) * ((n-1)!)^2 from h)
  have g : 1000 * exp 1 ≤ 2719 := by linarith only [exp_one_lt_d9]
  unfold target
  linarith only [f,mul_le_mul_of_nonneg_right g
    (show 0 ≤ (n:ℝ)^2 * (l:ℝ)^(n-1) by positivity)]

theorem integer (p : 2 ≤ n) (h : sufficient n l) (q : d^2 ≤ 4*l) :
    l + 2*(d+1) < 2*size n := by
  obtain ⟨_,G,e,j⟩ := achieved n
  obtain ⟨x,y,z,w⟩ := four_cycles j p
  have f : l < #(corners G x y) := by
    by_contra! m
    exact w.not_ge ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr m) _) (by positivity)).trans (checked h))
  rw [←e]
  exact (Nat.add_lt_add_right f _).trans_le (edge_cost z
    (q.trans (Nat.mul_le_mul_left _ f.le)))
#print axioms checked
#print axioms integer
end Bounds560.Lower
