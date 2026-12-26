import ErdosGraph3.StarAntitrace

/-!
# The integral trace obstruction on odd cycles

Let W be the sum of one forward and one backward step.
Let Q sum the powers of the three-step permutation over
a full odd period. The trace of B against any polynomial
C in W annihilating Q vanishes under the stated square
identities. In particular this needs no irreducibility test
for cyclotomic polynomials.
-/

noncomputable section
namespace Bounds552.Two
variable {V : Type} [Fintype V] [DecidableEq V] (s : Steps (ZMat V))
  {B D C : ZMat V} {l m : ℕ}

theorem odd_trace (per : s.p^(2*l+1) = 1) (h : Commute B (s.w 1))
    (b : B*B = 1+1+1+(D+D)+(D+D)-s.w 2)
    (pol : ∀ X, Commute X (s.w 1) → Commute X C)
    (kill : C*s.thirds l = 0) (sq : B*B*C = m • C - s.w 2*C) :
    (B*C).trace = 0 := by
  obtain ⟨Y,hy,a⟩ := averaged s per h b
  let K := (B*Y-Y*B)*s.diff + s.thirds l
  have reg : K.det ≠ 0 := by
    apply regular_det
    intro X e
    unfold K at e
    rw [map_add,map_mul,a,s.map_diff,s.map_thirds] at e
    exact (s.over red).nonsingular field_two (s.over_period red per) e
  have v := pol Y hy
  have y : Commute Y (B*B*C) := by
    rw [sq]
    exact (v.smul_right m).sub_right ((s.step_comm hy 2).mul_right v)
  have c := (pol _ (Commute.refl _)).symm
  have t := s.diff_comm (h.mul_left c)
  have z : s.thirds l*C = 0 := (s.thirds_comm c l).symm.eq.trans kill
  exact anti_trace reg (anti_full (pol B h) v y t.symm z kill)

#print axioms odd_trace
end Bounds552.Two
