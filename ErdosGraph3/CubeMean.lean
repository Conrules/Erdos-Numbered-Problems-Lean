import ErdosGraph3.CubeOrbit
import ErdosGraph3.LineLaw
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-!
# Averaging and resampling on the discrete cube

The uniform law is an instance of the finite probability interface
also used in the edge-distance files. All resampling arguments here
are bijections or finite rearrangements of sums.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V W : Type*} [Fintype V]

def uniform (V : Type*) [Fintype V] : Bounds934.Law (Finset V) where
  mass _ := (Fintype.card (Finset V) : ℝ)⁻¹
  nn _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem mean_sum (s : Finset W) (f : W → Finset V → ℝ) :
    (uniform V).E (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, (uniform V).E (f i) := by
  simp only [Bounds934.Law.E,mul_sum]
  rw [sum_comm]

theorem mean_equiv (e : Equiv.Perm (Finset V)) (f : Finset V → ℝ) :
    (uniform V).E (fun x => f (e x)) = (uniform V).E f :=
  Equiv.sum_comp e (fun x => (Fintype.card (Finset V) : ℝ)⁻¹ * f x)

variable [LinearOrder V]

def toggle (i : V) (x : Finset V) := if i ∈ x then x.erase i else insert i x

omit [Fintype V] in
theorem toggle_twice (i : V) (x : Finset V) : toggle i (toggle i x) = x := by
  by_cases h : i ∈ x
  · simp [toggle,h,insert_erase h]
  · simp [toggle,h]

omit [Fintype V] in
@[simp] theorem toggle_erase (i : V) (x : Finset V) :
    (toggle i x).erase i = x.erase i := by
  by_cases h : i ∈ x <;> simp [toggle,h]

omit [Fintype V] in
@[simp] theorem toggle_other {i j : V} (h : j ≠ i) {x : Finset V} :
    j ∈ toggle i x ↔ j ∈ x := by
  by_cases hi : i ∈ x <;> simp [toggle,hi,h]

theorem mean_toggle (i : V) (f : Finset V → ℝ) :
    (uniform V).E (fun x => f (toggle i x)) = (uniform V).E f :=
  mean_equiv (Function.Involutive.toPerm _ (toggle_twice i)) _

def exchange (B : Finset V) (p : Finset V × Finset V) :=
  (paste B p.2 p.1,paste B p.1 p.2)

omit [Fintype V] in
theorem exchange_twice (B : Finset V) : Function.Involutive (exchange B) := by
  rintro ⟨x,y⟩
  apply Prod.ext <;> ext a <;> by_cases ha : a ∈ B <;> simp [exchange,ha]

theorem resample (B : Finset V) (f : Finset V → ℝ) :
    (uniform V).E (fun x => (uniform V).E (fun y => f (paste B y x))) = (uniform V).E f := by
  let m := (Fintype.card (Finset V) : ℝ)⁻¹
  let e := Function.Involutive.toPerm _ (exchange_twice B)
  have h := Equiv.sum_comp e (fun p => m * (m * f p.1))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  have g : (uniform V).E (fun x => (uniform V).E (fun _ => f x)) = (uniform V).E f :=
    (uniform V).congr fun x => (uniform V).const _
  refine Eq.trans ?_ g
  simp only [Bounds934.Law.E,mul_sum]
  exact h

def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_nn (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> simp

theorem ind_le (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> simp

theorem mean_erase (i : V) (p : Finset V → Prop) :
    (uniform V).E (fun x => ind (p (x.erase i))) ≤
    2 * (uniform V).E (fun x => ind (p x)) := by
  have h (x : Finset V) :
      ind (p (x.erase i)) ≤ ind (p x) + ind (p (toggle i x)) := by
    by_cases u : i ∈ x
    · rw [toggle,if_pos u]
      exact le_add_of_nonneg_left (ind_nn _)
    · rw [erase_eq_of_notMem u]
      exact le_add_of_nonneg_right (ind_nn _)
  have b := (uniform V).mono h
  rw [(uniform V).add,mean_toggle i (fun x => ind (p x)),← two_mul] at b
  exact b

#print axioms mean_toggle
#print axioms resample
#print axioms mean_erase
end Bounds86
