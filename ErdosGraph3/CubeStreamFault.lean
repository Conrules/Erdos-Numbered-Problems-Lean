import ErdosGraph3.CubeStreamBill

/-!
# Charging errors only on lower corners with a unique winning pair

For i < j, true predicts that direction i has both edges.
Ties with neither pair complete are free. Ties with both pairs
complete incur exactly the usual square charge. Everything is
measured at the corner with the two relevant bits off.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] {I : Finset V} {f : Rules V}
  {i j : V} {x y : Finset V} {N : ℕ}

open Window

abbrev Forecast (V : Type*) := V → V → Finset V → Prop

def mistake (f : Rules V) (P : Forecast V) (i j : V) (x : Finset V) :=
  ind (i < j ∧ i ∉ x ∧ j ∉ x ∧ wrong f i j (P i j) x)

def expense (f : Rules V) (P : Forecast V) (i j : V) (x : Finset V) :=
  mistake f P i j x + ind (full f i j x)

def invoice (N : ℕ) (f : Rules V) (P : Forecast V) (i j : V) (x : Finset V) :=
  (N : ℝ)^2 / 2 * expense f P i j x

def preview (I : Finset V) (P : Forecast V) (x : Finset V) : Forecast V :=
  fun i j y => P i j (paste I y x)

variable {P : Forecast V}

theorem expense_nn (f : Rules V) (P : Forecast V) (i j : V) (x : Finset V) :
    0 ≤ expense f P i j x := add_nonneg (ind_nn _) (ind_nn _)

theorem invoice_nn (N : ℕ) (f : Rules V) (P : Forecast V) (i j : V) (x : Finset V) :
    0 ≤ invoice N f P i j x := mul_nonneg (by positivity) (expense_nn _ _ _ _ _)

theorem toggle_part (hi : i ∈ I) :
    paste I (toggle i y) x = toggle i (paste I y x) := by
  ext k
  by_cases e : k = i
  · subst k
    by_cases a : i ∈ y <;> simp [hi,toggle,a]
  simp only [mem_paste,toggle_other e]

theorem twin_part (hj : j ∈ I) (i : V) :
    twin (pin I f x) i j y = twin f i j (paste I y x) := by
  simp only [twin,pin,toggle_part hj]

theorem expense_part (P : Forecast V) (hi : i ∈ I) (hj : j ∈ I) :
    expense (pin I f x) (preview I P x) i j y = expense f P i j (paste I y x) := by
  have w : wrong (pin I f x) i j (preview I P x i j) y ↔
      wrong f i j (P i j) (paste I y x) := by
    simp only [wrong,twin_part hi,twin_part hj,preview]
  simp only [expense,mistake,w,full,pin,paste_add_in hi,paste_add_in hj]
  simp [hi,hj]

variable [Fintype V]

theorem billed (f : Rules V) (P : Forecast V) (N : ℕ) (I : Finset V) :
    bill (invoice N f P) I = (N : ℝ)^2 / 2 *
      (bill (mistake f P) I + pairs (sqRate f) I) := by
  unfold bill pairs invoice expense sqRate
  simp only [(uniform V).left,(uniform V).add,← mul_sum,sum_add_distrib]

theorem face_charge (hi : i ∈ I) (hj : j ∈ I) (x : Finset V) :
    charge (invoice N f P) I x i j = (N : ℝ)^2 / 2 *
      (uniform V).E (expense (pin I f x) (preview I P x) i j) := by
  unfold charge invoice
  rw [(uniform V).left]
  exact congrArg _ ((uniform V).congr fun _ => (expense_part P hi hj).symm)

theorem expense_eq (f : Rules V) (P : Forecast V) (lt : i < j) :
    (uniform V).E (expense f P i j) = fault f i j (P i j) + sqRate f i j := by
  unfold expense mistake
  simp only [lt,true_and,(uniform V).add]
  rfl

end Stream

#print axioms Stream.expense_part
#print axioms Stream.billed
#print axioms Stream.face_charge
end Bounds86
