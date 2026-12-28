import ErdosGraph3.CubeSweepBalance

/-!
# Bias at a pivot from one soft cut

Balance the two tests on equal-sized subsets of the two sides.
The main term has coefficient two because only missing bits
participate in tests at the lower corner. The other terms are
the projection error and an endpoint loss.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {V : Type*} [LinearOrder V] {I B C x : Finset V}
  {f : Rules V} {i j a b : V}

variable {p q : Finset V → ℝ}

variable [Fintype V]

omit [LinearOrder V] [Fintype V] in
theorem opposite (hp : UnitRange p) : UnitRange (fun x => 1-p x) :=
  fun x => ⟨sub_nonneg.mpr (hp x).2,sub_le_self _ (hp x).1⟩

theorem charge_nn (I : Finset V) (f : Rules V) (i : V) (hp : UnitRange p) :
    0 ≤ charge I f i p :=
  (uniform V).nnE fun x => add_nonneg (mul_nonneg (hp x).1 (ind_nn _))
    (mul_nonneg ((opposite hp) x).1 (ind_nn _))

theorem tests (b : Blind I f) (hi : i ∈ I) (hp : UnitRange p)
    (u : Fixed (insert i (post I i)) p) (v : Fixed (insert i (pre I i)) q)
    {L R : Finset V} (a : L ⊆ pre I i) (d : R ⊆ post I i)
    {s : ℕ} (hl : L.card = s) (hr : R.card = s) (ps : 0 < s) :
    (s : ℝ) * bias f i ≤ 2*s*charge I f i p + 8*s*distance p q + 4*Real.sqrt s := by
  have l := side_test f i hp (fun e => (mem_pre.mp (a e)).2.false) a
  have r := side_test f i (opposite hp) (fun e => (mem_post.mp (d e)).2.false) d
  rw [hl] at l
  rw [hr] at r
  have t := balance hp f u v a d hl hr ps
  have e (x : Finset V) : mark L p x * lower f i x +
      mark R (fun y => 1-p y) x * lower f i x +
      (mark R p x - mark L p x)*lower f i x = s*lower f i x := by
    unfold mark
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,hr]
    ring
  have w := (uniform V).congr e
  rw [(uniform V).add,(uniform V).add,(uniform V).left] at w
  unfold charge pay left right
  rw [(uniform V).add,← lower_mean b hi]
  linarith only [w,l,r,t]

theorem root_cost {s : ℕ} (hs : 0 < s) :
    4*Real.sqrt s ≤ 6*(s : ℝ)*rootLoss s := by
  have t : 4*Real.sqrt s ≤ 3*Real.sqrt (2*s) := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) s),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2*s),Real.sqrt_nonneg (2*(s:ℝ)),
      Nat.cast_nonneg (α := ℝ) s]
  linarith only [t,rootLoss_bound hs]

theorem direction (b : Blind I f) (hi : i ∈ I) (hp : UnitRange p)
    (u : Fixed (insert i (post I i)) p) (v : Fixed (insert i (pre I i)) q) :
    bias f i ≤ 2*charge I f i p + 8*distance p q + 6*rootLoss (width I i) := by
  rcases Nat.eq_zero_or_pos (width I i) with z|hs
  · rw [z,rootLoss_zero]
    have n : 0 ≤ distance p q := (uniform V).nnE fun _ => abs_nonneg _
    linarith only [bias_le f i,charge_nn I f i hp,n]
  obtain ⟨L,a,hl⟩ := exists_subset_card_eq
    (show width I i ≤ (pre I i).card from min_le_left _ _)
  obtain ⟨R,d,hr⟩ := exists_subset_card_eq
    (show width I i ≤ (post I i).card from min_le_right _ _)
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (width I i : ℝ))).mp
  linarith only [tests b hi hp u v a d hl hr hs,root_cost hs]

end Sweep

#print axioms Sweep.tests
#print axioms Sweep.root_cost
#print axioms Sweep.direction
end Bounds86
