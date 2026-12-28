import ErdosGraph3.CubeStateLimit
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Compact additive groups and stable decision regions

The metric of a compact seminormed additive commutative group
gives finite meshes at every positive scale. A polynomial state
may be classified by any directional decision rule. Only inputs
near a change of decision incur a stability cost.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {M : Type} [SeminormedAddCommGroup M] [CompactSpace M] {n k : ℕ}
  {H : Graph n} {ρ γ : ℝ}

def metricGauge (M : Type) [SeminormedAddCommGroup M] [CompactSpace M] : Gauge M where
  gap := dist
  refl := dist_self
  add := dist_add_add_le
  mesh r hr := by
    obtain ⟨s,_,t,u⟩ := finite_cover_balls_of_compact
      (isCompact_univ (X := M)) (show 0 < r/2 by positivity)
    let _ : Fintype s := t.fintype
    have e (x : M) : ∃ y : s, dist x y.val < r/2 := by
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (u (Set.mem_univ x))
      obtain ⟨b,c⟩ := Set.mem_iUnion.mp hz
      exact ⟨⟨z,b⟩,Metric.mem_ball.mp c⟩
    choose p hp using e
    refine ⟨Fintype.card s,fun x => Fintype.equivFin s (p x),?_⟩
    intro x y z
    have q := (Fintype.equivFin s).injective z
    have g := hp x
    rw [q] at g
    linarith only [g,hp y,dist_triangle x (p y).val y,dist_comm y (p y).val]

def changing (ρ : ℝ) (read : M → ZMod 2) (z : M) :=
  ∃ w, dist z w ≤ ρ ∧ read z ≠ read w

def BoundaryRule (M : Type) [SeminormedAddCommGroup M] (k : ℕ)
    (ρ γ : ℝ) (H : Graph n) :=
  ∃ (a : ArrayOf (Fin n) M) (read : Fin n → M → ZMod 2),
    (∀ i, ∀ s : Finset (Fin n), i ∉ s → k < s.card → a i s = 0) ∧
    (∀ i x, edgeRule H i x = read i (state univ a i x)) ∧
    (∑ i, risk (fun j x => changing ρ (read j) (state univ a j x)) i) ≤ γ * n

theorem BoundaryRule.regular (h : BoundaryRule M k ρ γ H) :
    (metricGauge M).Regular k ρ γ H := by
  obtain ⟨a,read,u,e,c⟩ := h
  refine ⟨a,_,?_,?_,c⟩
  · intro i _ b _ d _ g s _ ni nb nd t
    have p := u i (insert b s) (by simp [ni,g.ne.1.symm])
      (by rw [card_insert_of_notMem nb]; omega)
    have q := u i (insert d s) (by simp [ni,g.ne.2.symm])
      (by rw [card_insert_of_notMem nd]; omega)
    rw [p,q,Gauge.refl]
  · intro i _ b _ d _ _ x _ _ t _ w
    rw [e,e]
    exact not_not.mp fun z => t ⟨_,w,z⟩

#print axioms metricGauge
#print axioms BoundaryRule.regular
end Bounds86
