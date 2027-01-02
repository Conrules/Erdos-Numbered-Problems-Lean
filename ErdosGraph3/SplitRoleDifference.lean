import ErdosGraph3.SplitTrialRequest
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Recovering scores from small selections of roles

The finite-difference step in the proposed argument of Alweiss
(Hexagon 2612.02598v2, Section 8.2) works over arbitrary finite lists
of roles, even for a sum of signed scores. We use the parity of the
sum of two cardinalities to avoid subtraction in the exponents.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {I : Type*} [DecidableEq I]

def diff (f : Finset I → ℝ) (s : Finset I) : ℝ :=
  ∑ u ∈ s.powerset, (-1:ℝ)^(s.card + u.card) * f u

theorem diff_insert (f : Finset I → ℝ) {s : Finset I} {i : I} (h : i ∉ s) :
    diff f (insert i s) = diff (fun u => f (insert i u)) s - diff f s := by
  unfold diff
  rw [sum_powerset_insert h,card_insert_of_notMem h,← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro u hu
  have g := notMem_mono (mem_powerset.mp hu) h
  rw [card_insert_of_notMem g, show s.card + 1 + u.card = s.card + u.card + 1 by omega,
    show s.card + 1 + (u.card + 1) = s.card + u.card + 1 + 1 by omega,
    pow_succ _ (s.card + u.card + 1), pow_succ _ (s.card + u.card)]
  ring

theorem recover (f : Finset I → ℝ) (s : Finset I) :
    ∑ u ∈ s.powerset, diff f u = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [diff]
  | @insert i s h ih =>
    rw [sum_powerset_insert h,ih]
    have eqn (u : Finset I) (hu : u ∈ s.powerset) :
        diff f (insert i u) = diff (fun v => f (insert i v)) u - diff f u :=
      diff_insert f (notMem_mono (mem_powerset.mp hu) h)
    rw [sum_congr rfl eqn,sum_sub_distrib,ih,ih,add_sub_cancel]

def OrderAtMost (d : ℕ) (f : Finset I → ℝ) := ∀ s : Finset I, d < s.card → diff f s = 0

theorem from_support {d : ℕ} {f : Finset I → ℝ} {a : Finset I} (n : a.card ≤ d)
    (blind : ∀ i ∉ a, ∀ u : Finset I, f (insert i u) = f u) : OrderAtMost d f := by
  intro s h
  obtain ⟨i,v,w⟩ := not_subset.mp (show ¬s ⊆ a from
    fun p => h.not_ge ((card_le_card p).trans n))
  have eqn := diff_insert f (notMem_erase i s)
  rw [insert_erase v,show (fun u => f (insert i u)) = f from funext (blind i w),
    sub_self] at eqn
  exact eqn

omit [DecidableEq I] in
theorem OrderAtMost.sum {d : ℕ} {J : Type*} {F : J → Finset I → ℝ} {S : Finset J}
    (h : ∀ j ∈ S, OrderAtMost d (F j)) :
    OrderAtMost d (fun u => ∑ j ∈ S, F j u) := by
  intro s v
  simp only [diff,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero (fun j hj => h j hj s v)

theorem OrderAtMost.center {d : ℕ} {f : Finset I → ℝ} (h : OrderAtMost d f) (e : ℝ) :
    OrderAtMost d (fun u => f u - e) := by
  intro s v
  have hc : OrderAtMost d (fun _ : Finset I => e) :=
    from_support (a := ∅) (by simp) (by intros; rfl)
  simpa only [diff,mul_sub,sum_sub_distrib] using
    (show diff f s - diff (fun _ => e) s = 0 by rw [h s v,hc s v,sub_zero])

#print axioms recover
#print axioms from_support
end Bounds562.Role
