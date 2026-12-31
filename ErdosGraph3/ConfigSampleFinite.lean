import ErdosGraph3.ConfigSampleCost

/-!
# Finite simultaneous lower bounds

The construction has at least C(h,t,s)n^t edges and
avoids every j-edge configuration on hj+t or fewer
vertices for 2 ≤ j ≤ s. The constant is explicit.
-/

noncomputable section
namespace Bounds1157.Sample
open Finset Filter Bounds766
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t v : ℕ} {ε c p : ℝ}

def amplitude (h t s : ℕ) : ℝ := (2*(Rank.base (h+t):ℝ)*cost h t s)⁻¹

def constant (h t s : ℕ) := (cost h t s:ℝ) * (amplitude h t s)^2

lemma amplitude_spec (h t s : ℕ) :
    0 < amplitude h t s ∧ amplitude h t s ≤ 1 ∧
    2*(Rank.base (h+t):ℝ)*cost h t s*amplitude h t s = 1 := by
  have i := Rank.base_pos (h+t)
  have j := cost_pos h t s
  have u : (1:ℝ) ≤ 2*(Rank.base (h+t):ℝ)*cost h t s := by
    exact_mod_cast (show 1 ≤ 2*Rank.base (h+t)*cost h t s by
      exact Nat.mul_pos (Nat.mul_pos (by decide) i) j)
  have v := zero_lt_one.trans_le u
  exact ⟨inv_pos.mpr v,inv_le_one_of_one_le₀ u,mul_inv_cancel₀ v.ne'⟩

lemma constant_pos (h t s : ℕ) : 0 < constant h t s :=
  mul_pos (by exact_mod_cast cost_pos h t s) (pow_pos (amplitude_spec h t s).1 _)

lemma supply (y : 2*(h+t) ≤ n) (w : 0 ≤ p) (q : (n:ℝ)^h*p = c) :
    (n:ℝ)^t*c ≤ (Rank.base (h+t):ℝ) * (#(allEdges n (h+t))*p) := by
  have a := mul_le_mul_of_nonneg_right (Rank.ambient_lower y) w
  rw [pow_add] at a
  rw [all_card,← q]
  linarith only [a]

theorem finite (h t s : ℕ) (x : 0 < n) (y : 2*(h+t) ≤ n) :
    ∃ H : Finset (Finset (Fin n)), Uniform H (h+t) ∧ Sound h t s H ∧
      constant h t s * (n:ℝ)^t ≤ #H := by
  obtain ⟨u,v,l⟩ := amplitude_spec h t s
  have i : 1 ≤ (n:ℝ)^h := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n from x))
  have j := zero_lt_one.trans_le i
  let p := amplitude h t s / (n:ℝ)^h
  have a := (div_pos u j).le
  have b : p ≤ 1 := (div_le_one j).mpr (v.trans i)
  have q : (n:ℝ)^h*p = amplitude h t s := mul_div_cancel₀ _ j.ne'
  obtain ⟨H,z,e,f⟩ := sample (allEdges n (h+t)) a b h t s
  refine ⟨H,(all_uniform n (h+t)).sub z,e,?_⟩
  have k := supply y a q
  have g := total_cost a q u.le v x t s
  have r : 0 < (Rank.base (h+t):ℝ) := by exact_mod_cast Rank.base_pos _
  apply (mul_le_mul_iff_right₀ r).mp
  unfold constant
  linarith only [k,mul_le_mul_of_nonneg_left f r.le,mul_le_mul_of_nonneg_left g r.le,
    congrArg (fun z => z*((n:ℝ)^t*amplitude h t s)) l]

#print axioms amplitude_spec
#print axioms constant_pos
#print axioms supply
#print axioms finite
end Bounds1157.Sample
