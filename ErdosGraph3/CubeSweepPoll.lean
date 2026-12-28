import ErdosGraph3.CubeSweepAccount

/-!
# The weighted edge test on one side of a pivot

A vote for axis a is computed at the endpoint missing a. The
two signs at opposite endpoints cancel unless both edges are
present. On an entire side it suffices to pay for the single
indicator of some hit, plus the fluctuation in the number of
available zero bits.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {V : Type*} [LinearOrder V] {I B C x : Finset V}
  {f : Rules V} {i j a b : V}

variable {p q : Finset V → ℝ}

def mark (B : Finset V) (p : Finset V → ℝ) (x : Finset V) :=
  ∑ a ∈ B, p (x.erase a)

def blank (i : V) (B : Finset V) (x : Finset V) :=
  if i ∈ x then (0 : ℝ) else |totalSpin B x|

theorem blank_nn (i : V) (B x : Finset V) : 0 ≤ blank i B x := by
  unfold blank
  split <;> simp

theorem one_axis (f : Rules V) (i : V) (hp : UnitRange p) (ne : a ≠ i)
    (ha : a ∈ B) (x : Finset V) :
    p (x.erase a) * lower f i x + p ((toggle a x).erase a) * lower f i (toggle a x) ≤
      (1 - spin a x) * (p x * ind (offers f i B x)) +
      (1 - spin a (toggle a x)) * (p (toggle a x) * ind (offers f i B (toggle a x))) := by
  rw [toggle_erase,← mul_add]
  have w : lower f i x + lower f i (toggle a x) ≤
      2 * ind (offers f i B (x.erase a)) :=
    lower_axis ne x _ fun u v z => ⟨a,ha,u,notMem_erase _ _,v,z⟩
  refine (mul_le_mul_of_nonneg_left w (hp _).1).trans_eq ?_
  rw [spin_toggle]
  by_cases h : a ∈ x
  · rw [spin,if_pos h,toggle,if_pos h]
    ring
  rw [spin,if_neg h,erase_eq_of_notMem h]
  ring

theorem blank_bound (f : Rules V) (i : V) (B C : Finset V)
    (hp : UnitRange p) (x : Finset V) :
    -(totalSpin C x) * (p x * ind (offers f i B x)) ≤ blank i C x := by
  by_cases h : i ∈ x
  · have n : ¬ offers f i B x := fun ⟨_,_,t,_⟩ => t h
    simp [blank,ind,h,n]
  rw [blank,if_neg h]
  have a := mul_nonneg (hp x).1 (ind_nn (offers f i B x))
  have b := mul_le_one₀ (hp x).2 (ind_nn (offers f i B x)) (ind_le _)
  exact (mul_le_mul_of_nonneg_right (neg_le_abs _) a).trans
    (mul_le_of_le_one_right (abs_nonneg _) b)

variable [Fintype V]

theorem mean_blank (u : i ∉ C) :
    2 * (uniform V).E (blank i C) ≤ Real.sqrt C.card := by
  have t := spin_inter C C
  rw [inter_self] at t
  have v : (uniform V).E (fun x => |totalSpin C x|) ≤ Real.sqrt C.card := by
    apply Real.le_sqrt_of_sq_le
    refine ((uniform V).sq _).trans_eq ?_
    simp only [sq_abs]
    simpa only [sq] using t
  have e (x : Finset V) : blank i C x + blank i C (toggle i x) = |totalSpin C x| := by
    have r : totalSpin C (toggle i x) = totalSpin C x := sum_congr rfl fun a ha =>
      spin_other (show a ≠ i from fun z => u (z ▸ ha)) x
    rw [blank,blank,r]
    by_cases a : i ∈ x <;> simp [toggle,a]
  have g := (uniform V).congr e
  rw [(uniform V).add,mean_toggle,← two_mul] at g
  exact g.trans_le v

theorem side_test (f : Rules V) (i : V) (hp : UnitRange p) (u : i ∉ C) (t : C ⊆ B) :
    (uniform V).E (fun x => mark C p x * lower f i x) ≤
      C.card * (uniform V).E (fun x => p x * ind (offers f i B x)) +
      Real.sqrt C.card / 2 := by
  let g (x : Finset V) := p x * ind (offers f i B x)
  have e (a : V) (ha : a ∈ C) : (uniform V).E (fun x => p (x.erase a) * lower f i x) ≤
      (uniform V).E (fun x => (1-spin a x)*g x) := by
    have w := (uniform V).mono (one_axis f i hp (fun z => u (z ▸ ha)) (t ha))
    rw [(uniform V).add,(uniform V).add,
      mean_toggle a (fun x => p (x.erase a) * lower f i x),
      mean_toggle a (fun x => (1-spin a x)*g x)] at w
    linarith only [w]
  simp only [mark,sum_mul]
  rw [mean_sum C (fun a x => p (x.erase a) * lower f i x)]
  refine (sum_le_sum e).trans ?_
  rw [← mean_sum C (fun a x => (1-spin a x)*g x)]
  have v (x : Finset V) : ∑ a ∈ C, (1-spin a x)*g x ≤ C.card*g x + blank i C x := by
    rw [← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,sub_eq_add_neg,add_mul]
    exact add_le_add le_rfl (blank_bound f i B C hp x)
  have z := (uniform V).mono v
  rw [(uniform V).add,(uniform V).left] at z
  exact z.trans (add_le_add le_rfl (by linarith only [mean_blank u]))

end Sweep

#print axioms Sweep.one_axis
#print axioms Sweep.mean_blank
#print axioms Sweep.side_test
end Bounds86
