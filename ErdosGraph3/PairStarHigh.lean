import ErdosGraph3.PairStarKernel

/-!
# An explicit error for the upper tail

Keep one global estimate for all lists of at most 2n leaves.
This includes the doubled blocks used at each merge.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

lemma pr_nonneg (σ : Law X) (P : X → Prop) : 0 ≤ pr σ P :=
  avg_pos _ (fun _ => zero_le_one) _

lemma Test.high (u : Test μ σ F c e) (v : 0 < b) (l : c ≤ 1+b/2) :
    pr σ (Star.high μ F b) ≤ 2*e/b := by
  have x := u.rectangle (Star.high μ F b) (fun _ => True)
  have y : pr μ (fun _ => True) = 1 := by simp [pr,avg,μ.total]
  rw [y,mul_one] at x
  have t : (1+b) * pr σ (Star.high μ F b) ≤ val μ σ F
      (fun x => ind (Star.high μ F b x)) (fun _ => ind True) := by
    rw [event,←left,val]
    apply mean_mono
    intro a
    by_cases j : 1+b < z μ F a
    · simpa [ind,Star.high,j] using! j.le
    simp [ind,Star.high,j]
  rw [le_div_iff₀ v]
  linarith only [t,x,mul_le_mul_of_nonneg_right l (pr_nonneg σ (Star.high μ F b))]

lemma exp_cut (x : 0 < b) (v : b ≤ 1) (e : c ≤ b/4) : exp c ≤ 1+b/2 := by
  have w : 0 < 1+b/2 := by positivity
  apply (le_log_iff_exp_le w).mp
  refine e.trans (le_trans ?_ (one_sub_inv_le_log_of_pos w))
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ w]
  nlinarith only [x,v]

def top (n : ℕ) (L : ℝ) := exp (2*n*L)

def noise (n : ℕ) (L H b : ℝ) := 2*(2*n*exp (2*n*L-H))/b

structure Range (n : ℕ) (L δ b : ℝ) : Prop where
  cap : 0 ≤ L
  bpos : 0 < b
  small : b ≤ 1
  nonneg : 0 ≤ δ
  narrow : δ ≤ L
  size : 2*n*δ ≤ b/4

theorem Kernel.upper (v : Range n L δ b) (u : Kernel μ σ F k L H δ)
    (h : k ≤ 2*n) : pr σ (high μ F b) ≤ noise n L H b := by
  have l : (k:ℝ) ≤ 2*n := by exact_mod_cast h
  apply le_trans (u.test.high v.bpos (exp_cut v.bpos v.small
    ((mul_le_mul_of_nonneg_right l v.nonneg).trans v.size)))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul l (exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_right l v.cap) le_rfl))
      (exp_pos _).le (by positivity)) (by norm_num)) v.bpos.le

theorem Kernel.bound (v : Range n L δ b) (u : Kernel μ σ F k L H δ)
    (w : Kernel μ τ G m L H δ) (h : k+m ≤ 2*n) :
    Bound μ σ τ F G b (top n L) (noise n L H b) := by
  have j := u.combine w v.narrow
  exact ⟨fun a => (j.max a).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) v.cap)),j.upper v h⟩

#print axioms Test.high
#print axioms Kernel.upper
#print axioms Kernel.bound
end Bounds562.Star
