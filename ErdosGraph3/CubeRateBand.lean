import ErdosGraph3.CubeRateRecurrence

/-!
# Uniform finite estimates for the ordinary square count

Dividing by the number of ordinary squares costs only the
diagonal. At density at least p the diagonal sum is at least
pn, which absorbs the change in normalization on the upper
side since the profile is at most p.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rate

open Bounds86.Dense Bounds86.Shape

variable {m n : ℕ} {f : Rules (Fin n)} {g : Rules (Fin m)} {p q s : ℝ}

variable {z : ℝ}

theorem zero : profile 0 = 0 := by
  let k : Rules (Fin 1) := fun _ _ => 0
  have w : area k = 0 := by
    have t (i j : Fin 1) : whole k i j = 0 := by
      simp [whole,prob,both,twin_iff,k,ind,(uniform _).const]
    simp [area,pairs,t]
  have b : Blind univ k := fun _ _ _ => rfl
  have u := test (p := 0) (by decide) b (by rw [zero_mul]; exact mass_nn _)
  exact le_antisymm (by simpa [w] using u) (profile_nn (by norm_num))

theorem diagonal (h : 0 ≤ p) (hp : p ≤ 1) : profile p ≤ p := by
  have t := Shape.convex.2 (Set.mem_Iic.mpr (show (1:ℝ) ≤ 1 from le_rfl))
    (Set.mem_Iic.mpr (show (0:ℝ) ≤ 1 by norm_num))
    h (sub_nonneg.mpr hp) (by ring)
  simp only [smul_eq_mul,mul_one,mul_zero,add_zero,Rate.zero] at t
  linarith only [t,mul_le_mul_of_nonneg_left (profile_unit (show (1:ℝ) ≤ 1 from le_rfl)) h]

theorem upper (hn : 2 ≤ n) (h : 0 ≤ p) (hp : p ≤ 1) :
    ∃ H : Graph n, H ≤ cube n ∧ p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ) ∧
      (squareCount H : ℝ) ≤ (profile p + 6/((n:ℝ)-1))*squareCount (cube n) := by
  have l : 0 < n := by omega
  obtain ⟨f,b,u,w⟩ := attain l hp
  refine ⟨realize b,realize_sub _,?_,?_⟩
  · rw [threshold l (realize_sub _),realize_rule]
    exact u
  rw [ordinary_upper,realize_rule]
  rw [area_eq b] at w
  have v : (1:ℝ) < n := by exact_mod_cast hn
  have e := div_mul_cancel₀ (6:ℝ) (sub_pos.mpr v).ne'
  linarith only [u,w,mul_le_mul_of_nonneg_right (diagonal h hp) (Nat.cast_nonneg (α := ℝ) n),
    congrArg (· * (n:ℝ)) e]

theorem lower (hn : 2 ≤ n) (hp : p ≤ 1) {H : Graph n} (h : H ≤ cube n)
    (v : p*n*2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (profile p - 1/((n:ℝ)-1))*squareCount (cube n) ≤ (squareCount H : ℝ) := by
  have e : (1:ℝ) < n := by exact_mod_cast hn
  exact Shape.lower (by omega) hp h v (div_mul_cancel₀ _ (sub_pos.mpr e).ne').ge

end Rate

#print axioms Rate.zero
#print axioms Rate.diagonal
#print axioms Rate.upper
#print axioms Rate.lower
end Bounds86
