import ErdosGraph3.SplitModelLaw

/-!
# Product models with outside positions

The fields are pointwise factorizations, normalized centre data and
local tests on pairs and triples. In particular the condition on the
whole product is a pointwise domination by specified factors. There
is no upper integral test on a full list in this definition.
-/

noncomputable section
namespace Bounds562.Star.Model
open Finset SimpleGraph Real
open scoped Classical

open Split Delete Attach

variable {I X V Y : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype V] [Fintype Y]
  {μ ν : Law V} {σ : Law X} {F : X → V → ℝ} {c p q e b η ε L H D R : ℝ}
  {S : I → Law Y} {Z O : Finset I} {W : V → ℝ} {P : X → Prop}

structure Expansion (I Y : Type) [Fintype I] [DecidableEq I] [Fintype Y]
    (σ : Law X) (μ : Law V) (F : X → V → ℝ) where
  S : I → Law Y
  ν : Law V
  C : Coordinates S σ ν
  W : V → ℝ
  q : ℝ
  tilt : Tilt ν μ W q
  U : Finset (Finset I)
  T : Finset (Finset I)
  G : Finset I → (I → Y) → ℝ
  K : Finset I → (I → Y) → ℝ
  L : ℝ
  D : ℝ
  p : ℝ
  η : ℝ
  ε : ℝ
  tests : Triples S U T G K L D p η ε
  leaves : Delete.Leaves C.Z U T
  h : (I → Y) → ℝ
  support : On C.O h
  mask : Delete.Bound h 1
  centre : ∀ x, W (C.old x) =
    h x * layers K (host T C.O) x * layers G (host U C.O) x
  full : ∀ x, W (C.old x) * F (C.leaf x) (C.old x) ≤
    h x * layers K T x * layers G U x

variable (M : Expansion I Y σ μ F)

def mult := M.p^(M.U.card+M.T.card)
def mid := Delete.middle M.U.card M.T.card M.D M.p M.η
def fine := Delete.sharp M.U.card M.T.card M.L M.D M.p M.η M.ε

theorem centre_eq :
    Delete.centre M.S M.h M.G M.K M.U M.T M.C.O = M.q := by
  rw [← M.tilt.total,← old_sum M.C]
  exact mean_eq _ (fun x => (M.centre x).symm)

theorem weighted (P : X → Prop) :
    M.q * avg σ (z μ F) P ≤ Delete.count M.S (test M.C P) M.h M.G M.K M.U M.T := by
  rw [← Tilt.weighted M.C M.tilt]
  apply mean_mono
  intro x
  change _ ≤ (test M.C P x * M.h x * _) * _
  rw [mul_assoc (test M.C P x),mul_assoc (test M.C P x)]
  exact mul_le_mul_of_nonneg_left (M.full x) (ind_pos _)

theorem lists_upper (P : X → Prop) :
    M.q * avg σ (z μ F) P ≤ (mult M * M.q + mid M) * pr σ P + fine M := by
  have v := M.tests.leaves M.leaves (test_on M.C P) (test_bound M.C P)
    M.support M.mask M.C.disjoint
  rw [centre_eq M,test_sum M.C P] at v
  exact (weighted M P).trans v

#print axioms centre_eq
#print axioms weighted
#print axioms lists_upper
end Bounds562.Star.Model
