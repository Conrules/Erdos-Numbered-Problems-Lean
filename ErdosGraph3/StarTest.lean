import ErdosGraph3.StarTrace
import ErdosGraph3.StarShift

/-!
# A trace obstruction in the original graph

Remove the contribution of the shifted principal eigenvalue.
When the graph has even order this leaves an odd integer. All
square roots in this criterion are real.
-/

noncomputable section
namespace Bounds552
open SimpleGraph Matrix Real
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m r : ℕ} {p c t : ℝ}

def value (m r X Y : ℝ) :=
  -(8*m^2)*(m+1) + 4*m*(X-(m+1)*r) + 3*(Y-(m+1)*r^2)

def first (G : SimpleGraph V) [DecidableRel G.Adj] := (M G * M (gap G)).trace
def second (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (M G * (M (gap G) * M (gap G))).trace

theorem Near.shift_mix (h : Near G m r)
    (hc : c*(Fintype.card V : ℝ) = p-(m+1)) :
    mix m (shift G c) (M (gap G)) =
      value m r (first G) (second G) + approx m p r := by
  rw [mix,shift_trace,h.shift_one,h.shift_two,hc]
  unfold first second approx value
  ring

theorem Near.sign_test (h : Near G m r) (hr : r < m) (ev : Even (Fintype.card V))
    (ht : 0 ≤ t) (tm : t^2 = (m : ℝ)) :
    ∃ a : ℤ, Odd a ∧
      |8*(m : ℝ)^2*t*(a : ℝ) - value m r (first G) (second G)| * t ≤
        8*(r : ℝ)^2*((Fintype.card V : ℝ)+r) := by
  let p := √((m : ℝ)-r)
  have rle : (r : ℝ) ≤ m := by exact_mod_cast hr.le
  have mp : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_le r).trans_lt hr
  have pv : p^2 = (m : ℝ)-r := sq_sqrt (sub_nonneg.mpr rle)
  obtain ⟨c,hc,e⟩ := h.parameter pv
  have sh : (shift G c).IsHermitian := isHermitian_iff_isSymm.mpr (shift_sym G c)
  obtain ⟨a,ha,b⟩ := spectral_count sh (h.shift_sq e) mp ht tm h.missing rle ev
  rw [h.shift_mix hc,h.missing_two] at b
  have ep := approx_sign mp ht tm pv (le_of_eq (abs_of_nonneg (Nat.cast_nonneg r))) rle
  have sp : sign p = 1 := if_neg (not_lt.mpr (sqrt_nonneg _))
  rw [sp,Int.cast_one,mul_one] at ep
  refine ⟨a-1,?_,?_⟩
  · obtain ⟨k,hk⟩ := ha
    exact ⟨k-1,by omega⟩
  rw [Int.cast_sub,Int.cast_one]
  let V₀ := value m r (first G) (second G)
  let L := 8*(m : ℝ)^2*t
  have i := mul_le_mul_of_nonneg_right (abs_sub (L*(a : ℝ) - (V₀ + approx m p r))
    (L - approx m p r)) ht
  have z : L*((a : ℝ)-1)-V₀ =
      (L*(a : ℝ) - (V₀ + approx m p r)) - (L-approx m p r) := by ring
  change |L*((a : ℝ)-1)-V₀| * t ≤ _
  rw [z]
  unfold L V₀ at i ⊢
  linarith only [i,b,ep]

#print axioms Near.sign_test
end Bounds552
