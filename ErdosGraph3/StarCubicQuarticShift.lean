import ErdosGraph3.StarCubicQuarticCount
import ErdosGraph3.StarCubicFourth
import ErdosGraph3.StarCubicExterior

/-!
# The reduced quartic test on 816 vertices

Here the principal eigenvalue moves from 29 to exactly
five. No approximation is required in its contribution
to the mixed traces.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


lemma shift_four (h : Near G m 3) (s : ℝ) :
    (shift G s * (M (gap G) * (M (gap G) * (M (gap G) * M (gap G))))).trace =
    fourth G + s*(Fintype.card V : ℝ)*81 := by
  rw [shift,add_mul,Matrix.smul_mul,← Matrix.mul_assoc (J V),ones_left h.missing,
    Matrix.smul_mul,← Matrix.mul_assoc (J V),ones_left h.missing,
    Matrix.smul_mul,← Matrix.mul_assoc (J V),ones_left h.missing,
    Matrix.smul_mul,ones_left h.missing,trace_add,trace_smul,trace_smul,trace_smul,
    trace_smul,trace_smul,trace_J,fourth]
  simp only [smul_eq_mul,Nat.cast_ofNat]
  ring

theorem test28 (h : Frame G 28) {t : ℝ} (l : 5 ≤ t) (e : t^2 = 28) :
    ∃ a : ℤ, Even a ∧
      |351232*t*(a:ℝ) + 15212127/4 -
        (336*(#(solids G):ℝ) + 5*third G + (5/32)*fourth G)| ≤ 2448 := by
  have sz : Fintype.card V = 816 := h.size
  have ev : Even (Fintype.card V) := by rw [sz]; decide
  obtain ⟨c,hc,r⟩ := h.toNear.parameter (p := 5) (by norm_num)
  have sh : (shift G c).IsHermitian := isHermitian_iff_isSymm.mpr (shift_sym G c)
  have u := h.toNear.shift_sq r
  rw [Nat.cast_ofNat] at u
  obtain ⟨a,ha,b⟩ := quart_count sh u l e h.missing ev
  have w := expanded h hc
  push_cast at w
  rw [quartMix,w,shift_four h.toNear,hc,h.toNear.missing_two,sz,
    h.second_exact,poly,mainTerm] at b
  push_cast at b
  refine ⟨a,ha,?_⟩
  rw [abs_le] at b ⊢
  constructor <;> linarith only [b]
#print axioms shift_four
#print axioms test28
end Bounds552.Cubic
