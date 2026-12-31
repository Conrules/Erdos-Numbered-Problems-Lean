import ErdosGraph3.EvenStarStep

/-!
# The cost ratio for d groups

Use n as half the number of vertices, so dividing into d
groups gives an argument n/d in the recursive term.
The coefficient in front of n^(4/5) can be any real number
above d/(d^(4/5)−1).
-/

noncomputable section
namespace Bounds555.Star
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {V W C : Type} {d k m n q : ℕ}

open Filter Real
open scoped Topology

variable {a b c : ℝ}

def gain (d : ℕ) := ((d:ℝ)^(power 4)-1) / d
def bound (d : ℕ) := 2 * (gain d)^((power 4)⁻¹)

lemma gain_pos (z : 2 ≤ d) : 0 < gain d := by
  have g : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  exact div_pos (sub_pos.mpr (one_lt_rpow g (power_pos (by decide)))) (by positivity)

lemma bound_pos (z : 2 ≤ d) : 0 < bound d :=
  mul_pos (by norm_num) (Real.rpow_pos_of_pos (gain_pos z) _)

lemma choose (z : 2 ≤ d) (w : (gain d)⁻¹ < a) :
    ∃ b : ℝ, 1 < b ∧ d*b^4+a < a*(d:ℝ)^(power 4) := by
  have g : 1 < a*gain d := by
    apply (div_lt_iff₀ (gain_pos z)).mp
    rwa [one_div]
  have l : d*(1:ℝ)^4+a < a*(d:ℝ)^(power 4) := by
    rw [gain,← mul_div_assoc] at g
    have v := (lt_div_iff₀ (by positivity : 0 < (d:ℝ))).mp g
    rw [one_pow]
    linarith
  have h : Continuous (fun t : ℝ => d*t^4+a) := by fun_prop
  have y : Tendsto (fun t : ℝ => d*t^4+a) (𝓝[>] (1:ℝ)) (𝓝 (d*(1:ℝ)^4+a)) :=
    h.continuousWithinAt
  obtain ⟨b,i,j⟩ := (eventually_mem_nhdsWithin.and (y.eventually (gt_mem_nhds l))).exists
  exact ⟨b,i,j⟩

lemma smaller_cost (w : d*b^4+a < a*(d:ℝ)^(power 4)) (s : 0 < a) (n : ℕ) :
    (d*b^4+a)*(↑(n/d:ℕ):ℝ)^(power 4) ≤ a*(n:ℝ)^(power 4) := by
  have t : (d:ℝ)*↑(n/d:ℕ) ≤ (n:ℝ) := by exact_mod_cast Nat.mul_div_le n d
  have h := Real.rpow_le_rpow (by positivity) t (power_pos (by decide : 0 < 4)).le
  rw [Real.mul_rpow (by positivity) (by positivity)] at h
  refine (mul_le_mul_of_nonneg_right w.le (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h s.le
#print axioms gain_pos
#print axioms bound_pos
#print axioms choose
#print axioms smaller_cost
end Bounds555.Star
