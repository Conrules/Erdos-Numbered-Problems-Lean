import ErdosGraph3.StarContract
import ErdosGraph3.StarChange

/-!
# A commuting average that works modulo two

If B^2 is 3I minus the double step modulo four, subtract
I plus the single step. The resulting square is twice a
matrix acting on its mod-two kernel by the step difference.
Average the resulting commutator over the odd period.
-/

noncomputable section
namespace Bounds552.Two

variable {V : Type} [Fintype V] [DecidableEq V] (s : Steps (ZMat V))
  {B D : ZMat V} {l : ℕ}

omit [Fintype V] [DecidableEq V] in
theorem field_two (x : FMat V) : x+x = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero (x i j)

theorem square_shift (h : Commute B (s.w 1))
    (b : B*B = 1+1+1+(D+D)+(D+D)-s.w 2) :
    ∃ T U : ZMat V, T = B-(1+s.w 1) ∧ T*T = U+U ∧
      (∀ H : FMat V, red T * H = 0 → red U * H = red s.diff * H) := by
  let T := B-(1+s.w 1)
  let W := D-s.w 2
  let U := s.diff + (W+W) - (1+s.w 1)*T
  refine ⟨T,U,rfl,?_,?_⟩
  · have a := s.rec_left 0
    rw [Steps.start] at a
    unfold U W T Steps.diff
    rw [sub_mul,mul_sub B,mul_sub (1+s.w 1),b,
      mul_add B,add_mul (1 : ZMat V) (s.w 1) B, h.eq,
      add_mul (1 : ZMat V) (s.w 1) (1+s.w 1),mul_add (s.w 1),a]
    noncomm_ring
  · intro H k
    unfold U
    rw [map_sub,map_add,map_add _ W,field_two,add_zero,map_mul,
      sub_mul,mul_assoc, k,mul_zero,sub_zero]

theorem averaged (per : s.p^(2*l+1) = 1) (h : Commute B (s.w 1))
    (b : B*B = 1+1+1+(D+D)+(D+D)-s.w 2) :
    ∃ Y : ZMat V, Commute Y (s.w 1) ∧ red (B*Y-Y*B) = red s.diff := by
  obtain ⟨T,U,e,u,k⟩ := square_shift s h b
  have t : Commute T (s.w 1) := by
    rw [e]
    exact h.sub_left ((Commute.one_left _).add_left (Commute.refl _))
  obtain ⟨X,hx⟩ := commutator u (s.diff_comm t).eq k
  let Y := s.avg X l
  have g : Commute Y (s.w 1) := s.avg_comm per X
  refine ⟨Y,g,?_⟩
  have a : B*Y-Y*B = s.avg (T*X-X*T) l := by
    rw [s.avg_sub,s.avg_left t,s.avg_right t,e]
    change B*Y-Y*B = (B-(1+s.w 1))*Y - Y*(B-(1+s.w 1))
    rw [sub_mul,mul_sub,add_mul,mul_add,g.eq]
    noncomm_ring
  rw [a,s.map_avg,hx,s.map_diff]
  exact (s.over red).avg_diff field_two (s.over_period red per)

#print axioms averaged
end Bounds552.Two
