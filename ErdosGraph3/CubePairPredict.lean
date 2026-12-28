import ErdosGraph3.CubePeel
import ErdosGraph3.CubeRealize

/-!
# Predicting which parallel pair is complete

Let a predictor return true to name direction i and false to
name j. It is evaluated only on squares with just one complete
parallel pair. Squares with two complete pairs incur a separate
cost. In particular every fully present cube has perfect
predictors on all pairs, and the hypothesis permits full squares.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {f : Rules V} {i j : V} {L : Finset (Finset V)}

def both (f : Rules V) (i j : V) (x : Finset V) :=
  twin f i j x = 1 ∧ twin f j i x = 1

def wrong (f : Rules V) (i j : V) (p : Finset V → Prop) (x : Finset V) :=
  (p x ∧ twin f j i x = 1 ∧ twin f i j x ≠ 1) ∨
  (¬p x ∧ twin f i j x = 1 ∧ twin f j i x ≠ 1)

def Reads (L : Finset (Finset V)) (p : Finset V → Prop) :=
  ∀ x y, Agree L x y → (p x ↔ p y)

theorem twin_iff (f : Rules V) (i j : V) (x : Finset V) :
    twin f i j x = 1 ↔ f i x = 1 ∧ f i (toggle j x) = 1 := by simp [twin,ind]

theorem twin_ind (f : Rules V) (i j : V) (x : Finset V) :
    ind (twin f i j x = 1) = twin f i j x := by simp only [twin_iff]; rfl

theorem prediction_point (f : Rules V) (i j : V) (p : Finset V → Prop) (x : Finset V) :
    ind (p x) * twin f j i x + ind (¬p x) * twin f i j x =
      ind (wrong f i j p x) + ind (both f i j x) := by
  unfold wrong both
  nth_rw 1 [← twin_ind f j i x]
  nth_rw 1 [← twin_ind f i j x]
  by_cases a : p x <;> by_cases b : twin f i j x = 1 <;>
    by_cases c : twin f j i x = 1 <;> simp [ind,a,b,c]

variable [Fintype V]

theorem proj_twin_le (c : ClosedMasks L) (f : Rules V) (i j : V) (x : Finset V) :
    proj L (twin f i j) x ≤ 1 := by
  have z := c.mono (u := twin f i j) (v := fun _ => 1) (fun _ => ind_le _) x
  rwa [c.fixed (u := fun _ => 1) (fun _ _ _ => rfl)] at z

theorem prediction_bound (c : ClosedMasks L) (f : Rules V) (i j : V)
    {p : Finset V → Prop} (h : Reads L p) :
    crossRate f i j L ≤ prob (wrong f i j p) + prob (both f i j) := by
  have e (x : Finset V) : twin f j i x * proj L (twin f i j) x ≤
      ind (p x) * twin f j i x + ind (¬p x) * proj L (twin f i j) x := by
    by_cases a : p x
    · simp only [ind,a,if_true,not_true_eq_false,if_false,one_mul,zero_mul,add_zero]
      exact mul_le_of_le_one_right (ind_nn _) (proj_twin_le c _ _ _ _)
    · simp only [ind,a,if_false,not_false_eq_true,if_true,one_mul,zero_mul,zero_add]
      exact mul_le_of_le_one_left (projected_twin_nn c _ _ _ _) (ind_le _)
  have w := (uniform V).mono e
  have t (x y : Finset V) (m : Agree L x y) : ind (¬p x) = ind (¬p y) :=
    congrArg ind (propext (not_congr (h x y m)))
  rw [(uniform V).add,c.inner t,← (uniform V).add] at w
  simp only [prediction_point,(uniform V).add] at w
  exact w

theorem twin_self (b : Blind univ f) (i j : V) (x : Finset V) :
    twin f i j (toggle i x) = twin f i j x := by
  unfold twin
  rw [toggle_comm j i,b.toggle (mem_univ _),b.toggle (mem_univ _)]

omit [Fintype V] in
theorem twin_other (f : Rules V) (i j : V) (x : Finset V) :
    twin f i j (toggle j x) = twin f i j x := by
  unfold twin
  rw [toggle_twice,and_comm]

theorem both_rate (b : Blind univ f) (lt : i < j) : prob (both f i j) = 4 * sqRate f i j := by
  have z (x : Finset V) : both f i j (toggle i x) ↔ both f i j x := by
    rw [both,twin_self b,twin_other,both]
  have t (x : Finset V) : both f i j (toggle j x) ↔ both f i j x := by
    rw [both,twin_other,twin_self b,both]
  have a := half_face j (both f i j) t
  have d := half_face i (fun x => j ∉ x ∧ both f i j x) (fun x =>
    and_congr (not_congr (toggle_other lt.ne')) (z x))
  have v (x : Finset V) : (i ∉ x ∧ j ∉ x ∧ both f i j x) = full f i j x := by
    by_cases m : i ∈ x
    · simp [m,full]
    by_cases n : j ∈ x
    · simp [n,full]
    simp [m,n,full,both,twin_iff,toggle,lt,and_assoc]
  simp only [v] at d
  unfold prob sqRate
  linarith only [a,d]

#print axioms prediction_bound
#print axioms both_rate
end Bounds86
