import ErdosGraph3.CubeWindowMargin

/-!
# Separated groups of directions with a low-cost pivot

Each group carries a pivot, equally many witnesses before and
after it, and a smaller window containing the pivot. Distinct
groups have disjoint ordered spans. A low-cost pivot is one at
which moving to the smaller window raises the power by at most
one unit on the N³ scale.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window
variable {V : Type*} [LinearOrder V] {I J K : Finset V} {i j : V}

structure Cell (I : Finset V) where
  slot : Block I
  zone : Finset V
  sub : zone ⊆ I
  center : slot.p ∈ zone

namespace Cell

variable (A : Cell I)

def span := A.slot.support ∪ A.zone

theorem inside : A.span ⊆ I := by
  apply union_subset _ A.sub
  intro a ha
  rcases mem_insert.mp ha with rfl | h
  · exact A.slot.pin
  exact (A.slot.axis h).1

theorem core : A.zone ⊆ A.span := subset_union_right

theorem sides : A.slot.support ⊆ A.span := subset_union_left

theorem here : A.slot.p ∈ A.span := A.core A.center

theorem order {A B : Cell I} (a : Apart A.span B.span) : A.slot.Before B.slot :=
  fun i u j v => a i (A.sides u) j (B.sides v)

theorem separated {A B : Cell I} (a : Apart A.span B.span) : Apart A.zone B.zone :=
  fun i u j v => a i (A.core u) j (B.core v)

variable [Fintype V]

def jump (f : Rules V) := power A.zone f A.slot.p - power I f A.slot.p

structure Cheap (f : Rules V) (N : ℕ) : Prop where
  l : A.slot.lo.card = N^2
  r : A.slot.hi.card = N^2
  small : (N : ℝ)^3 * A.jump f ≤ 1

def value (f : Rules V) (N : ℕ) := A.slot.soft_pressure (reduced I f N) N

variable {A} {N : ℕ} {f : Rules V}

theorem Cheap.unit (a : A.Cheap f N) (p : 0 < N) (x : Finset V) :
    0 ≤ A.value f N x ∧ A.value f N x ≤ 1 :=
  ⟨A.slot.soft_pressure_nn _ _ _,A.slot.soft_pressure_le _ (reduced_valid I f N) p a.l x⟩

theorem Cheap.large (a : A.Cheap f N) (p : 0 < N) (b : Blind I f)
    (s : 11 ≤ (N : ℝ) * bias f A.slot.p) :
    2 ≤ (N : ℝ) * (uniform V).E (A.value f N) := by
  have t := A.slot.soft_pressure_bias _ (reduced_valid I f N) p a.l a.r
  unfold value
  linarith only [s,t,reduced_gain b A.slot.pin p]

end Cell

variable [Fintype V] {N : ℕ}

theorem paid_cross (p : 0 < N) (u : J ⊆ I) (v : K ⊆ I) (a : i ∈ J) (b : j ∈ K)
    (f : Rules V) :
    (uniform V).E (fun x => Soft.hit (reduced I f N) i j x * Soft.hit (reduced I f N) j i x) ≤
      cross f J K i j + N/4 * (power J f i - power I f i) +
      N/4 * (power K f j - power I f j) := by
  rw [← charge_mean u f N i j,← charge_mean v f N j i,cross,
    ← (uniform V).add,← (uniform V).add]
  apply (uniform V).mono
  intro x
  have r := (reduced_valid I f N).hit_le (v b) i x
  have s := (valid J f).hit_le a j x
  have t := mul_le_mul_of_nonneg_right (hit_bound p a I f j x)
    (Soft.hit_nn (reduced I f N) j i x)
  have w := mul_le_mul_of_nonneg_left (hit_bound p b I f i x)
    (Soft.hit_nn (score J f) i j x)
  linarith only [t,w,mul_le_mul_of_nonneg_left r (charge_nn I J f N i j x),
    mul_le_mul_of_nonneg_right s (charge_nn I K f N j i x)]

end Window

#print axioms Window.Cell.Cheap.large
#print axioms Window.paid_cross
end Bounds86
