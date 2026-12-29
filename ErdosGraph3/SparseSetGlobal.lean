import ErdosGraph3.SparseSetEntropy
import ErdosGraph3.SparseSetLocal

/-!
# Summation over vertices and maximum independent sets

Each edge contributes to its endpoints at most R times.
This is the only step that uses a uniform upper bound on the
sizes of the edges.
-/

noncomputable section
namespace Bounds766.Occupancy
open Finset
open scoped Classical

variable {X : Type*} {U S I A B P : Finset X}
  {H T : Finset (Finset X)} {v u x y : X} {R : ℕ} {δ L : ℝ}

lemma Sparse.sum_near (p : Sparse U H R) (a : 0 ≤ δ) (I : Finset X) :
    (∑ v ∈ U, near δ H v I) ≤ R * energy δ H I := by
  simp only [near,link,sum_filter]
  rw [sum_comm,energy,Finset.mul_sum]
  apply sum_le_sum
  intro A m
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have h : U.filter (· ∈ A) ⊆ A := fun _ q => (mem_filter.mp q).2
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card h).trans (p.small m).2)) (by positivity)

lemma Sparse.sum_pay (p : Sparse U H R) (a : 0 ≤ δ) (I : Finset X) :
    (∑ v ∈ U, pay δ H v I) ≤ 3*(#I:ℝ) + 8*R*energy δ H I := by
  have b (v : X) : pay δ H v I ≤ (if v ∈ I then 3 else 0) + 8*near δ H v I := by
    have u : 0 ≤ near δ H v I := sum_nonneg fun _ _ => by positivity
    unfold pay
    split <;> linarith
  have e := sum_le_sum (s := U) fun v _ => b v
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← Finset.mul_sum] at e
  have h : U.filter (· ∈ I) ⊆ I := fun _ q => (mem_filter.mp q).2
  linarith only [e,show (#(U.filter (· ∈ I)):ℝ) ≤ #I by exact_mod_cast card_le_card h,p.sum_near a I]

theorem Sparse.total_pay (p : Sparse U H R) (e : Real.exp (-L) = δ) (b : δ ≤ 1/2) :
    Z δ U H * (#U*L*δ) ≤ 3*mass δ U H + 8*R*amount δ U H := by
  have a := (Real.exp_pos _).trans_eq e
  have h := sum_le_sum (s := U) fun _ m => p.local_pay m e a.le b
  rw [sum_const,nsmul_eq_mul,← Finset.sum_mul,sum_comm] at h
  have f (I : Finset X) :
      (∑ v ∈ U, weight δ H I * pay δ H v I) ≤
      3*(weight δ H I * #I) + 8*R*(weight δ H I * energy δ H I) := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (p.sum_pay a.le I) (weight_nonneg ..)).trans_eq (by ring)
  have z := h.trans (sum_le_sum fun I _ => f I)
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at z
  unfold Z mass amount
  linarith only [z]

lemma Sparse.maximum (p : Sparse U H R) (δ : ℝ) :
    ∃ I ⊆ U, Free H I ∧ mass δ U H ≤ Z δ U H * #I := by
  let T := U.powerset.filter (Free H)
  have h : ∅ ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),p.empty⟩
  obtain ⟨I,m,top⟩ := exists_max_image T card ⟨∅,h⟩
  refine ⟨I,mem_powerset.mp (mem_filter.mp m).1,(mem_filter.mp m).2,?_⟩
  rw [Z,Finset.sum_mul]
  apply sum_le_sum
  intro J hJ
  by_cases good : Free H J
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (top J (mem_filter.mpr ⟨hJ,good⟩)))
      (weight_nonneg ..)
  simp [no_weight δ good]

theorem Sparse.balance (p : Sparse U H R) (e : Real.exp (-L) = δ)
    (l : 0 ≤ L) (b : δ ≤ 1/2) :
    ∃ I ⊆ U, Free H I ∧ (#U:ℝ)*L*δ ≤ (3+8*R*L)*#I + 8*R*(energy δ H ∅ + #U*δ) := by
  obtain ⟨I,u,g,h⟩ := p.maximum δ
  have z : 0 < Z δ U H := (Real.exp_pos _).trans_le (p.initial δ)
  refine ⟨I,u,g,(mul_le_mul_iff_right₀ z).mp ?_⟩
  linarith only [p.total_pay e b,mul_le_mul_of_nonneg_left (p.entropy e)
    (show 0 ≤ 8*(R:ℝ) by positivity),mul_le_mul_of_nonneg_left h
    (show 0 ≤ 3+8*(R:ℝ)*L by positivity)]

#print axioms Sparse.sum_pay
#print axioms Sparse.total_pay
#print axioms Sparse.maximum
#print axioms Sparse.balance
end Bounds766.Occupancy
