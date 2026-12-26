import ErdosGraph3.BooksCrossing

/-!
# A summability test for intervals reaching beyond the doubling point

The cost of a complete jump is charged to [m,2m). It consists of two
duplication costs, the width W beyond the doubling point, a rounding
term, and the mass of the intermediate successful starts.
-/

noncomputable section
namespace Bounds600
open Finset Filter
variable {m y x z n : ℕ} {P : ℕ → Prop} {f b : ℕ → ℝ}

theorem pay_padding (hm : 0 < m) (my : m ≤ y) (xm : x ≤ 2*m)
    (yz : y ≤ z) {w : ℕ} (zw : z ≤ x+w)
    (all : ∀ i ∈ Ioo y x, P i) :
    2*((z:ℝ)-y)/z ≤ 2*(1+(w:ℝ))/m + ∑ i ∈ Ico m (2*m), 4*mass P i := by
  have pm : (0:ℝ) < m := by positivity
  have mz : (m:ℝ) ≤ z := by exact_mod_cast my.trans yz
  have zy : (y:ℝ) ≤ z := by exact_mod_cast yz
  have len : (z:ℝ) ≤ y + #(Ioo y x) + 1 + (w:ℝ) := by
    exact_mod_cast (show z ≤ y + #(Ioo y x) + 1 + w by rw [Nat.card_Ioo]; omega)
  have sub : Ioo y x ⊆ Ico m (2*m) := by
    intro i hi
    obtain ⟨l,h⟩ := mem_Ioo.mp hi
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  calc
    _ ≤ 2*((z:ℝ)-y)/m := div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) (sub_nonneg.mpr zy)) pm mz
    _ ≤ 2*(1+(w:ℝ))/m + (#(Ioo y x):ℝ)*(2/m) := by
      rw [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right (by linarith only [len]) pm.le
    _ = 2*(1+(w:ℝ))/m + ∑ _i ∈ Ioo y x, 2/(m:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply add_le_add le_rfl
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
        (f := fun i => 4*mass P i) (fun i _ _ => mul_nonneg (by norm_num) (mass_nonneg P i)))
      refine sum_le_sum fun i hi => ?_
      obtain ⟨lo,up⟩ := mem_Ioo.mp hi
      have pi : (0:ℝ) < i := by exact_mod_cast hm.trans_le (by omega : m ≤ i)
      have im : (i:ℝ) ≤ 2*m := by exact_mod_cast up.le.trans xm
      rw [mass,if_pos (all i hi),← mul_div_assoc,mul_one,div_le_div_iff₀ pm pi]
      linarith only [im]

theorem double_criterion (b : ℕ → ℝ) (W : ℕ → ℕ)
    (pos : ∀ i, 0 ≤ f i) (hf : Summable f)
    (step : ∀ᶠ m in atTop, 0 ≤ b m ∧ (∀ i ≥ m, b i ≤ b m) ∧
      ∀ x ∈ Icc m (2*m), 2*b m + 2*(1+(W x:ℝ))/m ≤ ∑ i ∈ Ico m (2*m), f i) :
    Rich (Strong 2 b (fun x => 2*(x+W x))) := by
  intro bad
  let P := Strong 2 b (fun x => 2*(x+W x))
  let g := fun i => f i+4*mass P i
  have gp : ∀ i, 0 ≤ g i := fun i =>
    add_nonneg (pos i) (mul_nonneg (by norm_num) (mass_nonneg _ _))
  have gs : Summable g := hf.add (bad.mul_left 4)
  refine no_summable_path (r := 2) (by decide) id (fun _ => le_rfl) gp gs ?_
  filter_upwards [step,eventually_gt_atTop 0] with m h pm
  obtain ⟨pb,dec,pay⟩ := h
  obtain ⟨y,hy,x,hx,all,first,n,mn,z,hz,last⟩ := crossing pm _ pb dec W
  obtain ⟨my,ym⟩ := mem_Icc.mp hy
  obtain ⟨yx,xm⟩ := mem_Icc.mp hx
  obtain ⟨xz,zx⟩ := mem_Icc.mp hz
  let d := 2*((z:ℝ)-y)/z
  have dp : 0 ≤ d := div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (by exact_mod_cast yx.trans xz))) (Nat.cast_nonneg _)
  have inside := pad_density (pm.trans_le my) (yx.trans xz) 2
  have move := chain_cost (density_nonneg _ _) (density_nonneg _ _)
    (add_nonneg pb dp) pb
    (chain_cost (density_nonneg _ _) (density_nonneg _ _) pb dp first inside) last
  have middle := pay_padding pm my xm (yx.trans xz) zx all
  have cost : b m + d + b m ≤ ∑ i ∈ Ico m (2*m), g i := by
    unfold g d
    rw [sum_add_distrib]
    linarith only [middle,pay x (mem_Icc.mpr ⟨my.trans yx,xm⟩)]
  have sub : Ico m (2*m) ⊆ Ico m n := Ico_subset_Ico_right mn
  have full := cost.trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => gp i))
  refine ⟨n,by omega,by change m ≤ n; omega,?_⟩
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left full 1) (density_nonneg _ _)).trans move

#print axioms double_criterion
end Bounds600
