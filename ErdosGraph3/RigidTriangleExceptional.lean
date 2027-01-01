import ErdosGraph3.RigidTriangleHall
import ErdosGraph3.ThreeEdgesObstruction

/-!
# Erdős 545. The structure of an exceptional colouring

This applies to an attached triangle followed by arbitrary
allowed tree extensions. In any colouring of diagonal size
avoiding the pattern, exactly one monochromatic n-set
exists. The hypotheses on n hold for all sufficiently large n.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y Z F D' Q' : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ q s : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}


open Bounds87 Three

variable [Fintype V]

theorem classify [Fintype W] [Nonempty W] (m : Model G A B true) (k : #A = n)
    (b : A ∪ B = univ) (p : Wide n) (u : RamseyGaps.diag n ≤ Fintype.card W)
    (s : Safe G C) : State C univ n ∨ State Cᶜ univ n := by
  have e : ¬ Lands G (A ∪ B) C univ := by rw [b];exact fun z => s.1 z.copy
  have f : ¬ Lands G (A ∪ B) Cᶜ univ := by rw [b];exact fun z => s.2 z.copy
  exact orient ⟨m,k.le,e,m.limited k f⟩
    ⟨m,k.le,f,by rw [compl_compl];exact m.limited k e⟩ k k p (by rwa [card_univ])

theorem alone [Fintype W] [Nonempty W] (m : Model G A B true) (k : #A = n)
    (b : A ∪ B = univ) (p : Wide n) (u : RamseyGaps.diag n ≤ Fintype.card W)
    (s : Safe G C) :
    ∃! X : Finset W, (C.IsClique (X : Set W) ∨ Cᶜ.IsClique (X : Set W)) ∧ #X = n := by
  rcases classify m k b p u s with h|h
  · simpa only [subset_univ,true_and] using h.only
  have t := h.only
  rw [compl_compl] at t
  simpa only [subset_univ,true_and,or_comm] using t

theorem exceptional (m : Model G A B true) (k : #A = n)
    (b : A ∪ B = univ) (p : Wide n) (t : RamseyGaps.diag n < diagonalGraphRamsey G) :
    ∃ D : SimpleGraph (Fin (RamseyGaps.diag n)), Safe G D ∧ State D univ n := by
  obtain ⟨D,s⟩ := counter t
  have q := Spencer.trivial_size (show 1 ≤ n by have := p.1;omega)
  let : Nonempty (Fin (RamseyGaps.diag n)) := ⟨⟨0,by have := p.1;omega⟩⟩
  rcases classify m k b p (by simp) s with h|h
  · exact ⟨D,s,h⟩
  exact ⟨Dᶜ,s.flip,h⟩

theorem erdos_545_exceptional [DecidableRel G.Adj]
    (p : 192 ≤ n) (q : 4*n ≤ R n 3) (c : G.IsNClique n A)
    (l : t ≤ 3) (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t)
    (z : diagonalGraphRamsey (knPlusTEdges n t) < diagonalGraphRamsey G) :
    t = 3 ∧ Triangle G A ∧
      ∃ D : SimpleGraph (Fin (RamseyGaps.diag n)), Safe G D ∧ State D univ n := by
  obtain ⟨i,j,_⟩ := obstruction p c l u b z
  refine ⟨i,j,?_⟩
  obtain ⟨x,y,r,v⟩ := j
  exact exceptional (v.model (by rw [c.card_eq];omega) (by simp)) c.card_eq
    (union_compl A) ⟨by omega,q⟩ ((target_lower n t).trans_lt z)

#print axioms classify
#print axioms alone
#print axioms exceptional
#print axioms erdos_545_exceptional
end Bounds545.Rigid
