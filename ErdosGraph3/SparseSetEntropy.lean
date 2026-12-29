import ErdosGraph3.SparseSetInsert

/-!
# Energy control by comparison with independent sampling

The elementary inequality 1+x ≤ exp x lets us compare with
the product weights δ^|I| without taking logarithms of zero.
This works for edges of different sizes.
-/

noncomputable section
namespace Bounds766.Occupancy
open Finset
open scoped Classical

variable {X : Type*} {U S I A B P : Finset X}
  {H T : Finset (Finset X)} {v u x y : X} {R : ℕ} {δ L : ℝ}

def Z (δ : ℝ) (U : Finset X) (H : Finset (Finset X)) :=
  ∑ I ∈ U.powerset, weight δ H I

def mass (δ : ℝ) (U : Finset X) (H : Finset (Finset X)) :=
  ∑ I ∈ U.powerset, weight δ H I * (#I:ℝ)

def amount (δ : ℝ) (U : Finset X) (H : Finset (Finset X)) :=
  ∑ I ∈ U.powerset, weight δ H I * energy δ H I

lemma Sparse.initial (p : Sparse U H R) (δ : ℝ) :
    Real.exp (-energy δ H ∅) ≤ Z δ U H := by
  rw [← weight_free δ p.empty]
  exact single_le_sum (f := weight δ H) (fun _ _ => weight_nonneg ..)
    (mem_powerset.mpr (empty_subset U))

lemma sum_sizes (δ : ℝ) (U : Finset X) :
    (∑ I ∈ U.powerset, δ ^ #I) = (1+δ)^#U := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert v P h ih =>
    rw [sum_powerset_insert h,card_insert_of_notMem h,pow_succ,← ih,mul_add,mul_one,
      Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun I hI => ?_
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hI) h),pow_succ]

lemma weight_test (H : Finset (Finset X)) (U I : Finset X) (e : Real.exp (-L) = δ) :
    weight δ H I * (1+(energy δ H I-energy δ H ∅-#I*L-#U*δ)) ≤
      Real.exp (-energy δ H ∅-#U*δ) * δ^#I := by
  have a := (Real.exp_pos _).trans_eq e
  by_cases h : Free H I
  · rw [weight_free δ h]
    apply (mul_le_mul_of_nonneg_left (show 1+(energy δ H I-energy δ H ∅-#I*L-#U*δ) ≤
      Real.exp (energy δ H I-energy δ H ∅-#I*L-#U*δ) by
        rw [add_comm]; exact Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq
    have f : δ^#I = Real.exp (#I*(-L)) := by rw [Real.exp_nat_mul,e]
    rw [f,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [no_weight δ h,zero_mul]
  positivity

lemma partition_estimate (δ : ℝ) (a : 0 ≤ δ) (H : Finset (Finset X)) (U : Finset X) :
    (∑ I ∈ U.powerset, Real.exp (-energy δ H ∅-#U*δ) * δ^#I) ≤
    Real.exp (-energy δ H ∅) := by
  rw [← Finset.mul_sum,sum_sizes]
  have b : (1+δ)^#U ≤ (Real.exp δ)^#U :=
    pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  apply (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_nat_mul,← Real.exp_add,sub_add_cancel]

theorem Sparse.entropy (p : Sparse U H R) (e : Real.exp (-L) = δ) :
    amount δ U H ≤ Z δ U H * (energy δ H ∅ + #U*δ) + mass δ U H * L := by
  have a := (Real.exp_pos _).trans_eq e
  have t := (sum_le_sum (s := U.powerset) fun I _ => weight_test H U I e).trans
    ((partition_estimate δ a.le H U).trans (p.initial δ))
  have j (I : Finset X) :
      weight δ H I * (1+(energy δ H I-energy δ H ∅-#I*L-#U*δ)) =
      weight δ H I + weight δ H I * energy δ H I -
        weight δ H I * (energy δ H ∅ + #U*δ) - weight δ H I * #I * L := by ring
  simp only [j,sum_add_distrib,sum_sub_distrib,← Finset.sum_mul] at t
  unfold amount Z mass
  unfold Z at t
  linarith only [t]

#print axioms sum_sizes
#print axioms weight_test
#print axioms Sparse.entropy
end Bounds766.Occupancy
