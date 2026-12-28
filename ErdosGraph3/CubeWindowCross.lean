import ErdosGraph3.CubeWindowTest

/-!
# Pairs viewed from disjoint ordered windows

The upper bound only needs a bound on the product of two
positive parts of conditional pair scores. One way to certify
it is by a test observable from each window. It can depend
arbitrarily on all the bits outside the two windows.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window

variable {V : Type*} [LinearOrder V] {I J K : Finset V} {i j : V}

def Apart (J K : Finset V) : Prop := ∀ a ∈ J, ∀ b ∈ K, a < b

theorem Apart.out (a : Apart J K) (u : i ∈ J) (v : j ∈ K) :
    j ∉ J ∧ i ∉ K :=
  ⟨fun w => (a j w j v).false,fun w => (a i u i w).false⟩

variable [Fintype V] {f : Rules V} {e : V → V → ℝ}

def cross (f : Rules V) (J K : Finset V) (i j : V) :=
  (uniform V).E fun x => Soft.hit (score J f) i j x * Soft.hit (score K f) j i x

def Control (I : Finset V) (f : Rules V) (e : V → V → ℝ) :=
  ∀ J ⊆ I, ∀ K ⊆ I, Apart J K → ∀ i ∈ J, ∀ j ∈ K, cross f J K i j ≤ e i j

def Tests (I : Finset V) (f : Rules V) (e : V → V → ℝ) :=
  ∀ J ⊆ I, ∀ K ⊆ I, Apart J K → ∀ i ∈ J, ∀ j ∈ K,
    ∃ p : Finset V → Prop, Observed J i p ∧ Observed K j p ∧
      misses f i j p + misses f j i (fun x => ¬p x) ≤ e i j

theorem test_le {p : Finset V → Prop} (a : Apart J K) (u : i ∈ J) (v : j ∈ K)
    (s : Observed J i p) (t : Observed K j p) :
    cross f J K i j ≤ misses f i j p + misses f j i (fun x => ¬p x) := by
  have z := a.out u v
  refine le_trans ?_ (add_le_add (observable f s u z.1) (observable f (neg t) v z.2))
  rw [← (uniform V).add]
  apply (uniform V).mono
  intro x
  by_cases h : p x
  · simp only [ind,if_pos h,if_neg (not_not.mpr h),mul_one,mul_zero,add_zero]
    exact mul_le_of_le_one_right (Soft.hit_nn _ _ _ _) ((valid K f).hit_le v i x)
  · simp only [ind,if_neg h,if_pos h,mul_zero,mul_one,zero_add]
    exact mul_le_of_le_one_left (Soft.hit_nn _ _ _ _) ((valid J f).hit_le u j x)

theorem Tests.control (t : Tests I f e) : Control I f e := by
  intro J h K l a i u j v
  obtain ⟨_,c,d,w⟩ := t J h K l a i u j v
  exact (test_le a u v c d).trans w

theorem Control.restrict (c : Control I f e) (s : J ⊆ I) : Control J f e :=
  fun _ u _ v => c _ (u.trans s) _ (v.trans s)

end Window

#print axioms Window.test_le
#print axioms Window.Tests.control
end Bounds86
