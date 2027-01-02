import ErdosGraph3.SplitCubicProfile

/-!
# The two-factor star moment as a triangle sum

Only the first triangle vertex consists of repeated variables.
The coefficient with differences at the common indices gives
the signed joint moment, with two separate private powers.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {μ : X → ℝ} {ν : Y → ℝ} {τ : Z → ℝ} {W : X → Y → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {H : Type} [Fintype H]

variable {m r : ℕ} {K : ℝ}
  {w : S → ℝ} {β : S → H → ℝ} {b : S → Y → ℝ} {c : S → Z → ℝ}
  {U : S → H → Y → ℝ} {V : S → H → Z → ℝ} {G : S → Y → Z → ℝ}

def twoValue (m r : ℕ) (β : S → H → ℝ) (U : S → H → Y → ℝ)
    (V : S → H → Z → ℝ) (s : S) (y : Y) (z : Z) :=
  value m r (β s) ![(fun h => U s h y),(fun h => V s h z)]

def first (m r : ℕ) (U : S → H → Y → ℝ) :=
  (arm (slot m r (0 : Fin 2)) U).mask (common m r)

def second (m r : ℕ) (V : S → H → Z → ℝ) :=
  (arm (slot m r (1 : Fin 2)) V).mask (common m r)

omit [Fintype S] [Fintype Y] [Fintype Z] in
theorem two_terms (s : S) (y : Y) (z : Z) :
    twoValue m r β U V s y z =
      ∑ u, iid (β s) u * (first m r U s u y * second m r V s u z) := by
  rw [twoValue,← expansion]
  refine sum_congr rfl fun u _ => ?_
  rw [Fin.prod_univ_two]
  simp only [first,second,Switch.mask,arm,marked,one_mul,strip]
  rfl

omit [Fintype S] in
theorem two_cycle (s : S) :
    ∑ y, ∑ z, b s y * c s z * G s y z * twoValue m r β U V s y z =
      cycle (iid (β s)) (b s) (c s) (first m r U s) (G s)
        (Function.swap (second m r V s)) := by
  conv_rhs => rw [cycle,sum_comm]
  apply sum_congr rfl
  intro y _
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [two_terms,Finset.mul_sum]
  exact sum_congr rfl fun u _ => by unfold Function.swap; ring

#print axioms two_terms
#print axioms two_cycle
end Bounds562.Cubic
