import ErdosGraph3.CubeDiscount
import ErdosGraph3.CubeStateScore

/-!
# Separate prices for edits and undecided outputs

Decisions close to the boundary are charged only on the small
terminal face. Actual edits are charged using the second moment,
so their price is independent even of the terminal dimension.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {I : Finset V} {t : ℝ} {N B : ℕ}
  {f g : Rules V} {bad : ArrayOf V Prop}

def account (t : ℝ) (N B : ℕ) (f g : Rules V) (bad : ArrayOf V Prop) (i : V) :=
  discount t N f g i - penalty N B * risk bad i

theorem account_le (a : 0 < t) (b : 2*t ≤ 1) (N B : ℕ)
    (f g : Rules V) (bad : ArrayOf V Prop) (i : V) : account t N B f g bad i ≤ N :=
  (sub_le_self _ (mul_nonneg (penalty_nn _ _) ((uniform V).nnE (fun _ => ind_nn _)))).trans
    (discount_le a b N f g i)

theorem account_sum (t : ℝ) (N B : ℕ) (f g : Rules V) (bad : ArrayOf V Prop)
    (I : Finset V) :
    (∑ i ∈ I, account t N B f g bad i) =
      (N : ℝ) * (∑ i ∈ I, bias f i) - I.card * (2*N*t) -
      price t N * (∑ i ∈ I, err f g i) - penalty N B * (∑ i ∈ I, risk bad i) := by
  simp only [account,discount,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

variable [LinearOrder V]

theorem mean_err (I : Finset V) (f g : Rules V) (i : V) :
    (uniform V).E (fun x => err (pin I f x) (pin I g x) i) = err f g i :=
  resample I (fun x => ind (f i x ≠ g i x))

theorem mean_discount (t : ℝ) (N : ℕ) (I : Finset V) (f g : Rules V) :
    (uniform V).E (fun x => ∑ i ∈ I, discount t N (pin I f x) (pin I g x) i) =
      ∑ i ∈ I, discount t N f g i := by
  rw [mean_sum I (fun i x => discount t N (pin I f x) (pin I g x) i)]
  simp only [discount,(uniform V).sub,(uniform V).const,(uniform V).left,bias_pin,mean_err]

theorem mean_account (t : ℝ) (N B : ℕ) (I : Finset V) (f g : Rules V) (bad : ArrayOf V Prop) :
    (uniform V).E (fun x => ∑ i ∈ I,
      account t N B (pin I f x) (pin I g x) (pinBad I bad x) i) =
      ∑ i ∈ I, account t N B f g bad i := by
  simp only [account,sum_sub_distrib,(uniform V).sub,mean_discount]
  rw [mean_sum I (fun i x => penalty N B * risk (pinBad I bad x) i)]
  apply congrArg (_ - ·)
  refine sum_congr rfl ?_
  intro i _
  rw [(uniform V).left]
  exact congrArg (_ * ·) (resample I (fun x => ind (bad i x)))

variable {M : Type*} [AddCommMonoid M] {D : Gauge M} {z : ArrayOf V M} {ρ r : ℝ}

theorem Gauge.Stable.account (s : D.Stable ρ I z g bad) (l : D.Layer 0 r I z)
    (hr : 0 ≤ r) (e : 2^B * r ≤ ρ) (pn : 0 < N) (u : blockSize N ≤ B)
    (a : 0 < t) (b : 2*t ≤ 1) (v : 1 ≤ (N : ℝ)*t)
    (size : I.card = B) (h : Blind I f) (c : Blind I g) (q : SquareFree I f) :
    (∑ i ∈ I, Bounds86.account t N B f g bad i) ≤ 8 * I.card := by
  subst B
  have y (x : Finset V) :
      (∑ i ∈ I, discount t N (Bounds86.pin I f x) (Bounds86.pin I g x) i) ≤
        8 * I.card + (N : ℝ) * I.card * ind (somewhere I (flags I bad) x) := by
    by_cases m : somewhere I (flags I bad) x
    · rw [ind,if_pos m,mul_one]
      have w := sum_le_sum (s := I) (fun i _ => discount_le a b N
        (Bounds86.pin I f x) (Bounds86.pin I g x) i)
      rw [sum_const,nsmul_eq_mul,mul_comm] at w
      exact w.trans (le_add_of_nonneg_left (by positivity))
    · rw [ind,if_neg m,mul_zero,add_zero]
      exact side_discount pn a b v u (q.pin Subset.rfl x) (h.pin Subset.rfl x)
        (c.pin Subset.rfl x) (s.clean l hr e m)
  have w := (uniform V).mono y
  rw [mean_discount,(uniform V).add,(uniform V).const,(uniform V).left] at w
  have j := (face_union I (flags I bad)).trans
    (mul_le_mul_of_nonneg_left (flags_union I bad) (by positivity))
  simp only [Bounds86.account,sum_sub_distrib,← mul_sum]
  rw [sub_le_iff_le_add,penalty,mul_assoc ((N : ℝ)*I.card)]
  exact w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left j (by positivity)))

#print axioms mean_discount
#print axioms mean_account
#print axioms Gauge.Stable.account
end Bounds86
