import ErdosGraph3.CubeCutError
import Mathlib.Analysis.Real.Sqrt

/-!
# A telescoping bound for the loss at a single position

A block with s axes on each side costs at most 1/√(2s) in
directional bias in addition to the two crossing terms. We
majorize it by √(2s+1) - √(2s-1), which also pays for an endpoint
when the real square root of a negative argument is set to zero.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

def rootLoss (s : ℕ) : ℝ := Real.sqrt (2*s+1) - Real.sqrt (2*s-1)

theorem rootLoss_nn (s : ℕ) : 0 ≤ rootLoss s :=
  sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))

@[simp] theorem rootLoss_zero : rootLoss 0 = 1 := by norm_num [rootLoss,Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr zero_le_one : (-1 : ℝ) ≤ 0)]

theorem rootLoss_sum (n : ℕ) :
    (∑ s ∈ range n, rootLoss s) = Real.sqrt (2*n-1) := by
  induction n with
  | zero => norm_num [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr zero_le_one : (-1 : ℝ) ≤ 0)]
  | succ n ih =>
    rw [sum_range_succ,ih,rootLoss,Nat.cast_succ,
      show (2 : ℝ)*(n+1)-1 = 2*n+1 by ring]
    ring

theorem rootLoss_bound {s : ℕ} (p : 0 < s) :
    Real.sqrt (2*s) / 2 ≤ (s : ℝ) * rootLoss s := by
  have ps : (1 : ℝ) ≤ s := by exact_mod_cast p
  let a := Real.sqrt (2*s+1)
  let b := Real.sqrt (2*s-1)
  let c := Real.sqrt (2*s)
  have u : a^2 = 2*s+1 := Real.sq_sqrt (by positivity)
  have v : b^2 = 2*s-1 := Real.sq_sqrt (by linarith)
  have w : c^2 = 2*s := Real.sq_sqrt (by positivity)
  have t : a+b ≤ 2*c := by
    nlinarith only [u,v,w,sq_nonneg (a-b),show 0 ≤ c from Real.sqrt_nonneg _]
  have r : 1 ≤ (a-b)*c := by
    have l : 0 ≤ a-b := rootLoss_nn s
    linarith only [u,v,mul_le_mul_of_nonneg_left t l]
  change c/2 ≤ (s : ℝ) * (a-b)
  have y := mul_le_mul_of_nonneg_right r (show 0 ≤ c from Real.sqrt_nonneg _)
  rw [mul_assoc,← sq,w] at y
  linarith

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V} {f : Rules V}

def toll (I : Finset V) (f : Rules V) (i : V) :=
  4 * (uniform V).E (fun x => ind (FirstHit I f i x)) +
  2 * (uniform V).E (fun x => ind (Crossing I f i x))

theorem toll_nn (I : Finset V) (f : Rules V) (i : V) : 0 ≤ toll I f i :=
  add_nonneg (mul_nonneg (by norm_num) ((uniform V).nnE fun _ => ind_nn _))
    (mul_nonneg (by norm_num) ((uniform V).nnE fun _ => ind_nn _))

theorem total_toll (h : SideSymmetric I f) : ∑ i ∈ I, toll I f i ≤ 6 := by
  simp only [toll,sum_add_distrib,← mul_sum]
  linarith only [first_sum h,crossing_sum h]

theorem Block.direction (A : Block I) (h : SideSymmetric I f) (q : SquareFree I f)
    (c : Blind I f) {s : ℕ} (hl : A.lo.card = s) (hr : A.hi.card = s) :
    bias f A.p ≤ toll I f A.p + rootLoss s := by
  by_cases p : 0 < s
  · have u := variation_sq A.disj
    rw [hl,hr,← two_mul] at u
    have v := (div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le u)
      (by norm_num : (0 : ℝ) ≤ 2)).trans (rootLoss_bound p)
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (s : ℝ))).mp
    rw [mul_add]
    exact (A.cut_bias h q c hl hr).trans (add_le_add le_rfl v)
  · rw [show s = 0 by omega,rootLoss_zero]
    exact (bias_le _ _).trans (le_add_of_nonneg_left (toll_nn _ _ _))

def width (I : Finset V) (i : V) := min (pre I i).card (post I i).card

theorem direction_loss (h : SideSymmetric I f) (q : SquareFree I f) (c : Blind I f)
    {i : V} (hi : i ∈ I) :
    bias f i ≤ toll I f i + rootLoss (width I i) := by
  obtain ⟨L,u,l⟩ := exists_subset_card_eq
    (show width I i ≤ (pre I i).card from min_le_left _ _)
  obtain ⟨R,v,r⟩ := exists_subset_card_eq
    (show width I i ≤ (post I i).card from min_le_right _ _)
  let A : Block I := ⟨i,L,R,hi,fun _ z => mem_pre.mp (u z),fun _ z => mem_post.mp (v z)⟩
  exact A.direction h q c l r

#print axioms rootLoss_bound
#print axioms total_toll
#print axioms direction_loss
end Bounds86
