import ErdosGraph3.SplitRoleChoice
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Jensen

/-!
# Mass under genuine duplication of a variable

Here the copies are sampled independently given all other positions.
The base may have mass less than two. Fill the deficit at a dummy point
with value zero and apply convexity of a natural power.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]
  {k : ℕ} {p : X → ℝ} {g : X → Y → ℝ} {P : X → Y → Prop}

theorem moment {f : X → ℝ} (pn : ∀ x, 0 ≤ p x) (pm : ∑ x, p x ≤ 2)
    (fn : ∀ x, 0 ≤ f x) (hk : k ≠ 0) :
    2*((∑ x, p x*f x)/2)^k ≤ ∑ x, p x * (f x)^k := by
  have h : (1 - ∑ x, p x/2) + ∑ x, p x/2 = 1 := sub_add_cancel _ _
  have v : 0 ≤ 1 - ∑ x, p x/2 := by rw [← sum_div]; linarith
  have j := (convexOn_pow k).map_add_sum_le
    (fun x _ => div_nonneg (pn x) (show (0:ℝ) ≤ 2 by norm_num)) h
    (p := f) (fun x _ => fn x) v (q := 0) (Set.mem_Ici.mpr le_rfl)
  simp only [smul_eq_mul,mul_zero,zero_add,zero_pow hk,div_mul_eq_mul_div,← sum_div] at j
  linarith

def baseMass (p : X → ℝ) (g : X → Y → ℝ) (P : X → Y → Prop) :=
  ∑ x, p x * (∑ y, if P x y then g x y else 0)

def copies (D : Type*) [Fintype D] (g : X → Y → ℝ) (x : X) (u : D → Y) :=
  ∏ i, g x (u i)

def every (D : Type*) (P : X → Y → Prop) (x : X) (u : D → Y) :=
  ∀ i, P x (u i)

omit [Fintype X] in
theorem copy_sum (D : Type*) [Fintype D] (g : X → Y → ℝ) (P : X → Y → Prop) (x : X) :
    (∑ u : D → Y, if every D P x u then copies D g x u else 0) =
    (∑ y, if P x y then g x y else 0) ^ Fintype.card D := by
  let f (_ : D) (y : Y) := if P x y then g x y else 0
  have e (u : D → Y) : (if every D P x u then copies D g x u else 0) =
      ∏ i, f i (u i) := by
    by_cases h : every D P x u
    · rw [if_pos h]
      exact prod_congr rfl (fun i _ => (if_pos (h i)).symm)
    rw [if_neg h]
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (show f i (u i) = 0 from if_neg hi)).symm
  simp only [e,← Fintype.prod_sum (κ := fun _ => Y) f,f,prod_const,card_univ]

theorem duplicate (D : Type*) [Fintype D] [Nonempty D] (pn : ∀ x, 0 ≤ p x)
    (pm : ∑ x, p x ≤ 2) (gn : ∀ x y, 0 ≤ g x y) (P : X → Y → Prop) :
    2*(baseMass p g P / 2)^Fintype.card D ≤ baseMass p (copies D g) (every D P) := by
  simp only [baseMass,copy_sum]
  apply moment pn pm _ Fintype.card_pos.ne'
  exact fun x => sum_nonneg fun y _ => by split <;> first | exact gn x y | exact le_rfl

#print axioms moment
#print axioms duplicate
end Bounds562.Role
