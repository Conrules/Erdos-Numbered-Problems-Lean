import ErdosGraph3.BipartiteWeight
import ErdosGraph3.BipartiteWindow

/-!
# The low block of the bordered graph satisfies the sign hypotheses

The residual matrix on the low class is the shortfall matrix
minus the all-ones matrix there. Every shortfall is nonnegative.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset Matrix
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t b : ℕ} {H : Finset V}

theorem border_nn (G : SimpleGraph V) [DecidableRel G.Adj] (m t b : ℕ) :
    ∀ i j, 0 ≤ border G m t b i j := by
  rintro (_|i) (_|j) <;> simp [border,adjMatrix_apply]
  split <;> simp

theorem Frame.residue_sign (h : Frame G m t b H) :
    ∀ i j, 0 ≤ residue G m t i j + Trace.cut (lows H) (Trace.J _) i j := by
  rintro (_|i) (_|j)
  · simp [residue,Trace.cut,lows]
  · simp [residue,Trace.cut,lows]
  · simp [residue,Trace.cut,lows]
  by_cases u : i ∈ H <;> by_cases v : j ∈ H <;>
    simp [residue,Trace.cut,lows,h.drop_eq,u,v]

theorem Frame.residue_supp (h : Frame G m t b H) :
    ∀ i ∉ lows H, ∀ j, residue G m t i j = 0 := by
  rintro (_|i) n (_|j) <;> try rfl
  have a : i ∈ H := by simpa [lows] using n
  simp [residue,h.saturated a,h.drop_eq,a]

theorem Frame.stage (h : Frame G m t b H) (irr : ¬ IsSquare (t*m+1)) :
    ∃ P, Trace.Stage (border G m t b) (residue G m t) P
      (t*m+1) (top m t) t (↑(t-b:ℕ)) (lows H) := by
  obtain ⟨P,p⟩ := Trace.project h.regular.symmetric
  have v : #(lows H) = t*m+1+(t-b) := by
    have w := h.count_low
    have bt := h.extra.trans h.pos
    unfold top at w
    omega
  refine ⟨P,h.regular,h.low_rim,Trace.supported h.residue_supp,p,?_,by exact_mod_cast v,by omega⟩
  have z : (border G m t b).trace + (#(lows H):ℚ) = top m t := by
    rw [border_trace,add_comm,← Nat.cast_add,h.count_low]
  rw [h.regular.sum_trace p (Nat.succ_pos _) irr]
  linarith

theorem Frame.cube (h : Frame G m t b H) (irr : ¬ IsSquare (t*m+1))
    (pos : b < t) (bound : (t-b)^2+12*(t-b) ≤ 4*t*m) : False := by
  obtain ⟨P,a⟩ := h.stage irr
  apply a.cube_gap (border_nn _ _ _ _) h.residue_sign (by exact_mod_cast Nat.sub_pos_of_lt pos)
  exact_mod_cast (show (t-b)^2+12*(t-b)+4 ≤ 4*(t*m+1) by linarith only [bound])

#print axioms Frame.cube
end Bounds558.Extremal
