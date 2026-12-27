import ErdosGraph3.BipartiteTensor
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# A symmetric array from a prescribed quadratic character pattern

For a symmetric Hadamard sign matrix S of order r, choose field
elements aᵢ so that χ(aᵢ+aⱼ)=Sᵢⱼ. The array on I × K is

    H((i,x),(j,y)) = (x+y)² / (aᵢ+aⱼ).

The differences between two row blocks give quadratic equations.
The number of solutions in one column block is at most one plus
a common character times the product of the two signs. The
character contributions cancel over all column blocks.

Compare the use of quadratic character patterns in Szöllősi,
“Mutually unbiased bases, Gauss sums and the asymptotic existence
of Butson Hadamard matrices”, Proposition 3.2. We impose symmetry
through sums of the same labels on both sides and count solutions
directly in the field.
-/

noncomputable section
namespace Bounds558.Signs
open Finset
open scoped Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K] [DecidableEq K]
  {S : I → I → ℤ} {a : I → K}

local notation "χ" => quadraticChar K

structure Pattern (S : I → I → ℤ) : Prop where
  sign : ∀ i j, S i j = 1 ∨ S i j = -1
  symm : ∀ i j, S i j = S j i
  cancel : ∀ i j, i ≠ j → ∑ k, S i k * S j k = 0

def array (a : I → K) (u v : I × K) := (u.2+v.2)^2/(a u.1 + a v.1)

omit [DecidableEq K] [Fintype K] [Fintype I] in
theorem symmetry (a : I → K) (u v : I × K) : array a u v = array a v u := by
  rw [array,array,add_comm u.2,add_comm (a u.1)]

omit [DecidableEq K] [Fintype K] in
theorem square_identity {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (x y z : K) :
    (v*(x+z)-u*(y+z))^2 =
      u*v*((v-u)*((x+z)^2/u - (y+z)^2/v) + (x-y)^2) := by
  field_simp
  ring

theorem distinct_count (odd : ringChar K ≠ 2) {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (d : u ≠ v) (x y b : K) :
    ((#(univ.filter fun z => (x+z)^2/u - (y+z)^2/v = b) : ℕ) : ℤ) ≤
      χ u * χ v * χ ((v-u)*b + (x-y)^2) + 1 := by
  let t := u*v*((v-u)*b + (x-y)^2)
  have e : χ t = χ u * χ v * χ ((v-u)*b+(x-y)^2) := by
    unfold t
    rw [map_mul,map_mul]
  rw [← e,← quadraticChar_card_sqrts odd t]
  apply Int.ofNat_le.mpr
  apply card_le_card_of_injOn (fun z => v*(x+z)-u*(y+z))
  · intro z hz
    change z ∈ univ.filter _ at hz
    apply Set.mem_toFinset.mpr
    change (v*(x+z)-u*(y+z))^2 = t
    rw [square_identity hu hv,(mem_filter.mp hz).2]
  · intro z _ w _ eq
    exact sub_eq_zero.mp (mul_left_cancel₀ (sub_ne_zero.mpr d)
      (show (u-v)*(z-w) = (u-v)*0 by linear_combination -eq))

theorem same_count (odd : ringChar K ≠ 2) {u x y : K}
    (hu : u ≠ 0) (ne : x ≠ y) (b : K) :
    #(univ.filter fun z => (x+z)^2/u - (y+z)^2/u = b) ≤ 1 := by
  apply card_le_one.mpr
  intro z hz w hw
  have f := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
  rw [← sub_div,← sub_div,div_left_inj' hu] at f
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (mul_ne_zero (Ring.two_ne_zero odd) (sub_ne_zero.mpr ne))
  linear_combination f

theorem Pattern.different (p : Pattern S)
    (h : ∀ i j, χ (a i+a j) = S i j) : Function.Injective a := by
  intro i j e
  by_contra ne
  have g (k : I) (_ : k ∈ univ) : S i k*S j k = 1 := by
    have w : S i k = S j k := by rw [← h,← h,e]
    rw [w]
    rcases p.sign j k with x|x <;> simp [x]
  have z := p.cancel i j ne
  rw [sum_congr rfl g,sum_const,card_univ,nsmul_eq_mul,mul_one] at z
  have f : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

theorem Pattern.table (p : Pattern S) (odd : ringChar K ≠ 2)
    (h : ∀ i j, χ (a i+a j) = S i j) : Table (array a) (Fintype.card I) := by
  have nz (i j : I) : a i + a j ≠ 0 := by
    intro e
    have w := h i j
    rw [e,quadraticChar_zero] at w
    rcases p.sign i j with f|f <;> omega
  refine ⟨symmetry _,?_⟩
  rintro ⟨i,x⟩ ⟨j,y⟩ ne b
  rw [card_filter,Fintype.sum_prod_type]
  simp only [array]
  by_cases e : i = j
  · subst j
    have u : x ≠ y := fun a => ne (Prod.ext rfl a)
    apply le_trans (b := ∑ _ : I, 1)
    · exact sum_le_sum fun k _ => (card_filter _ _).symm.le.trans (same_count odd (nz _ _) u b)
    · simp
  let v := χ ((a j-a i)*b+(x-y)^2)
  have w (k : I) (_ : k ∈ univ) :
      ((∑ z : K, if (x+z)^2/(a i+a k)-(y+z)^2/(a j+a k) = b then 1 else 0 : ℕ):ℤ) ≤
        S i k*S j k*v+1 := by
    have d : a i+a k ≠ a j+a k := fun f => e (p.different h (add_right_cancel f))
    have z := distinct_count odd (nz _ _) (nz _ _) d x y b
    rw [card_filter,h,h,add_sub_add_right_eq_sub] at z
    exact z
  have f := sum_le_sum w
  rw [← Nat.cast_sum,sum_add_distrib,← Finset.sum_mul,p.cancel i j e,zero_mul,zero_add,
    sum_const,card_univ,nsmul_eq_mul,mul_one] at f
  exact_mod_cast f

theorem Pattern.design (p : Pattern S) (odd : ringChar K ≠ 2)
    (h : ∀ i j, χ (a i+a j) = S i j) : Design K (Fintype.card I) :=
  ⟨I × K,_,array a,Fintype.card_prod _ _,p.table odd h⟩

#print axioms Pattern.table
#print axioms Pattern.design
end Bounds558.Signs
