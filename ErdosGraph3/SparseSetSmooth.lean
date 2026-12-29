import ErdosGraph3.SparseSetSwitch

/-!
# Replacing all insertion factors without changing the sum

Pair states differing at a chosen site. The product of the
other factors is unchanged on each pair. Both the original
and the averaged factors can be used in that product.
-/

noncomputable section
namespace Bounds766.Occupancy
open Finset
open scoped Classical

variable {X : Type*} {U S I A B P : Finset X}
  {H T : Finset (Finset X)} {v u x y : X} {R : ℕ} {δ L : ℝ}

lemma pair_average (δ : ℝ) (H : Finset (Finset X)) (m : site v A ∉ I) :
    (1+rate δ H (site v A) I)*avg δ H v A I =
      factor δ A I + rate δ H (site v A) I * factor δ A (insert (site v A) I) := by
  have h : 0 < 1+rate δ H (site v A) I := add_pos_of_pos_of_nonneg one_pos (rate_nonneg ..)
  dsimp only [avg]
  rw [erase_eq_of_notMem m,mul_div_cancel₀ _ h.ne']

theorem replace_one (δ : ℝ) (H : Finset (Finset X)) (h : site v A ∈ P)
    (f : Finset X → ℝ) (same : ∀ I, f (insert (site v A) I) = f I) :
    (∑ I ∈ P.powerset, weight δ H I * (factor δ A I * f I)) =
    ∑ I ∈ P.powerset, weight δ H I * (avg δ H v A I * f I) := by
  rw [pair_sum h,pair_sum h]
  apply sum_congr rfl
  intro I hI
  have m := notMem_mono (mem_powerset.mp hI) (notMem_erase _ _)
  rw [same,weight_insert δ H m,avg_pair]
  generalize weight δ H I = z
  have q := pair_average δ H (v := v) (A := A) m
  linarith only [congrArg (fun x => z * f I * x) q]

lemma Sparse.site_mem (p : Sparse U H R) (h : A ∈ link H v) : site v A ∈ U.erase v :=
  mem_erase.mpr ⟨(p.site_ok h).2,p.inside (mem_link.mp h).1 (p.site_ok h).1⟩

theorem Sparse.replace (p : Sparse U H R) (δ : ℝ) (sub : T ⊆ link H v)
    (f : Finset X → ℝ) (same : ∀ A ∈ T, ∀ I, f (insert (site v A) I) = f I) :
    (∑ I ∈ (U.erase v).powerset, weight δ H I * (f I * ∏ A ∈ T, factor δ A I)) =
    ∑ I ∈ (U.erase v).powerset, weight δ H I * (f I * ∏ A ∈ T, avg δ H v A I) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | @insert A T m ih =>
    obtain ⟨h,t⟩ := insert_subset_iff.mp sub
    have e : ∀ I, f (insert (site v A) I) * (∏ B ∈ T, factor δ B (insert (site v A) I)) =
        f I * (∏ B ∈ T, factor δ B I) := by
      intro I
      rw [same A (mem_insert_self ..)]
      congr 1
      exact prod_congr rfl fun B hB =>
        factor_far (p.outside (t hB) h (ne_of_mem_of_not_mem hB m)) _ _
    have b : ∀ B ∈ T, ∀ I,
        f (insert (site v B) I) * avg δ H v A (insert (site v B) I) =
        f I * avg δ H v A I := by
      intro B hB I
      rw [same B (mem_insert_of_mem hB),p.avg_far h (t hB)
        (ne_of_mem_of_not_mem hB m).symm]
    have q := replace_one δ H (p.site_mem h) (fun I => f I * ∏ B ∈ T, factor δ B I) e
    have r := ih t (fun I => f I * avg δ H v A I) b
    simp only [prod_insert m,mul_assoc,mul_left_comm] at q r ⊢
    exact q.trans r

theorem Sparse.avg_prod (p : Sparse U H R) (δ : ℝ) (v : X) :
    (∑ I ∈ (U.erase v).powerset, weight δ H I * rate δ H v I) =
    ∑ I ∈ (U.erase v).powerset, weight δ H I * ∏ A ∈ link H v, avg δ H v A I := by
  simpa only [one_mul,rate] using p.replace δ (v := v) (Subset.refl _) (fun _ => 1)
    (fun _ _ _ => rfl)

theorem Sparse.avg_loss (p : Sparse U H R) (δ : ℝ) (v : X) :
    (∑ I ∈ (U.erase v).powerset, weight δ H I * (∑ A ∈ link H v, (1-avg δ H v A I))) =
    ∑ I ∈ (U.erase v).powerset, weight δ H I * (∑ A ∈ link H v, (1-factor δ A I)) := by
  simp only [Finset.mul_sum]
  rw [sum_comm,sum_comm (s := (U.erase v).powerset)]
  refine sum_congr rfl fun A hA => ?_
  simp only [mul_sub,mul_one,sum_sub_distrib]
  congr 1
  simpa only [mul_one] using (replace_one δ H (p.site_mem hA)
    (fun _ => 1) (fun _ => rfl)).symm

#print axioms replace_one
#print axioms Sparse.avg_prod
#print axioms Sparse.avg_loss
end Bounds766.Occupancy
