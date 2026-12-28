import ErdosGraph3.CubeSweepSwitch

/-!
# Balancing the two weighted tests

An exact double sum separates the comparison of two present
bits from the fluctuations in the number of present bits on
the two sides. Both fluctuations vanish from the bound when
the pivot is present.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {V : Type*} [LinearOrder V] {I B C x : Finset V}
  {f : Rules V} {i j a b : V}

variable {p q : Finset V → ℝ}

variable {L R : Finset V} {s : ℕ}

theorem cross_sum (p : Finset V → ℝ) (hl : L.card = s) (hr : R.card = s) (x : Finset V) :
    (∑ a ∈ L, ∑ b ∈ R, cross p a b x) =
      (s : ℝ)*(mark R p x - mark L p x) +
      totalSpin L x * (mark R p x - s*p x) - totalSpin R x * (mark L p x - s*p x) := by
  let A (a : V) := 1 + spin a x
  let D (a : V) := p (x.erase a) - p x
  have e : (∑ a ∈ L, ∑ b ∈ R, cross p a b x) =
      (∑ a ∈ L, A a) * (∑ b ∈ R, D b) - (∑ a ∈ L, D a) * (∑ b ∈ R, A b) := by
    rw [sum_mul,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by unfold cross A D; ring
  rw [e]
  simp only [A,D,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,hl,hr,totalSpin,mark]
  ring

theorem mark_bound (hp : UnitRange p) (C x : Finset V) :
    |mark C p x - C.card*p x| ≤ C.card := by
  have a : 0 ≤ mark C p x := sum_nonneg fun _ _ => (hp _).1
  have b : mark C p x ≤ C.card :=
    (sum_le_sum (s := C) (fun i _ => (hp (x.erase i)).2)).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_one])
  have c := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) C.card) (hp x).2
  have d := mul_nonneg (Nat.cast_nonneg (α := ℝ) C.card) (hp x).1
  exact abs_le.mpr ⟨by linarith only [a,c],by linarith only [b,d]⟩

theorem spin_mark (hp : UnitRange p) (f : Rules V) (i : V) (B C x : Finset V) :
    |totalSpin B x * (mark C p x - C.card*p x) * lower f i x| ≤ C.card * blank i B x := by
  by_cases a : i ∈ x
  · simp [lower,blank,a]
  rw [blank,if_neg a,abs_mul,abs_mul,mul_comm (C.card : ℝ) |totalSpin B x|]
  refine (mul_le_of_le_one_right (by positivity) (lower_abs _ _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left (mark_bound hp C x) (abs_nonneg _)

theorem balance_point (hp : UnitRange p) (f : Rules V) (i : V)
    (hl : L.card = s) (hr : R.card = s) (x : Finset V) :
    (s : ℝ) * ((mark R p x - mark L p x)*lower f i x) ≤
      (∑ a ∈ L, ∑ b ∈ R, cross p a b x * lower f i x) +
      s*(blank i L x + blank i R x) := by
  have a := (abs_le.mp (spin_mark hp f i L R x)).1
  have b := (abs_le.mp (spin_mark hp f i R L x)).2
  rw [hr] at a
  rw [hl] at b
  simp only [← sum_mul,cross_sum p hl hr]
  linarith only [a,b]

variable [Fintype V]

theorem balance (hp : UnitRange p) (f : Rules V) (u : Fixed (insert i (post I i)) p)
    (v : Fixed (insert i (pre I i)) q) (a : L ⊆ pre I i) (b : R ⊆ post I i)
    (hl : L.card = s) (hr : R.card = s) (ps : 0 < s) :
    (uniform V).E (fun x => (mark R p x - mark L p x)*lower f i x) ≤
      4*s*distance p q + Real.sqrt s := by
  have m (j : V) (hj : j ∈ L) :
      (uniform V).E (fun x => ∑ k ∈ R, cross p j k x * lower f i x) ≤
      s * (4 * distance p q) := by
    rw [mean_sum R (fun k x => cross p j k x * lower f i x)]
    exact (sum_le_sum (fun _ hk => cross_mean f u v (a hj) (b hk))).trans_eq
      (by rw [sum_const,nsmul_eq_mul,hr])
  have z := sum_le_sum m
  rw [sum_const,nsmul_eq_mul,hl] at z
  have l := mean_blank (show i ∉ L from fun hi => (mem_pre.mp (a hi)).2.false)
  have r := mean_blank (show i ∉ R from fun hi => (mem_post.mp (b hi)).2.false)
  rw [hl] at l
  rw [hr] at r
  have t := (uniform V).mono (balance_point hp f i hl hr)
  rw [(uniform V).left,(uniform V).add,(uniform V).left,(uniform V).add,
    mean_sum L (fun j x => ∑ k ∈ R, cross p j k x * lower f i x)] at t
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (s : ℝ))).mp
  linarith only [t,z,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left r (Nat.cast_nonneg (α := ℝ) s)]

end Sweep

#print axioms Sweep.cross_sum
#print axioms Sweep.balance_point
#print axioms Sweep.balance
end Bounds86
