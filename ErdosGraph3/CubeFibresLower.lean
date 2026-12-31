import ErdosGraph3.CubeFibresWindow

/-!
# Erdős 576. A positive secondary term on infinitely many orders

For the full three-cube we obtain the mixed-replacement
leading coefficient on all large orders. On infinitely many
orders the lower bound exceeds this exact main term by more
than 0.038 n^(5/4). The leading coefficient is the one in
Theorem 3 of https://hexagonmath.org/pdf/2612.00032v1 .
The positive correction comes from selecting entire levels
in an affine polarity rather than random replacement.
The conjectured exponent 8/5 remains open.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

open Real
variable {p n m : ℕ} {c : ℝ}

open Filter
variable {r A X : ℝ}

lemma use_order (h : c < lead*r^3) (u : 0 < r)
    (e : r^2*(n:ℝ) ≤ m) (mn : m ≤ n)
    (v : lead*m*√(m:ℝ) ≤ extremalNumber m Q3) :
    c*n*√(n:ℝ) ≤ extremalNumber n Q3 := by
  have a := sqrt_le_sqrt e
  rw [sqrt_mul (sq_nonneg _),sqrt_sq u.le] at a
  have l := lead_pos
  calc
    _ ≤ lead*(r^2*n)*(r*√(n:ℝ)) := by
      linarith only [mul_le_mul_of_nonneg_right h.le (show 0 ≤ (n:ℝ)*√(n:ℝ) by positivity)]
    _ ≤ lead*m*√(m:ℝ) := mul_le_mul (mul_le_mul_of_nonneg_left e l.le) a
      (by positivity) (by positivity)
    _ ≤ _ := v.trans (Nat.cast_le.mpr (pad mn))

theorem erdos_576_lower (h : c < lead) :
    ∀ᶠ n : ℕ in atTop, c*n*√(n:ℝ) ≤ extremalNumber n Q3 := by
  obtain ⟨r,u,b,t⟩ := parameter h
  filter_upwards [choice u b] with n s
  obtain ⟨p,hp,e,w,z,m,k⟩ := s
  exact use_order t u k m (pay_loss hp e w z)

theorem frequently_two_terms :
    ∃ᶠ n : ℕ in atTop, lead*n*√(n:ℝ) + nextTerm*n*√(√(n:ℝ)) ≤
      (extremalNumber n Q3:ℝ) + 3*n := by
  apply frequently_atTop.mpr
  intro k
  obtain ⟨n,⟨p,hp,e,w,_,_,r⟩,g⟩ :=
    ((choice (r := 1/2) (by norm_num) (by norm_num)).and
      (eventually_ge_atTop (4*k))).exists
  have b : 4*(k:ℝ) ≤ n := by exact_mod_cast g
  have m : (k:ℝ) ≤ sizeAt p := by linarith only [r,b]
  exact ⟨sizeAt p,by exact_mod_cast m,two_term hp e w⟩

theorem erdos_576_correction (h : c < nextTerm) :
    ∃ᶠ n : ℕ in atTop, lead*n*√(n:ℝ) + c*n*√(√(n:ℝ)) < (extremalNumber n Q3:ℝ) := by
  have t : Tendsto (fun n : ℕ => √(√(n:ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have v := (t.const_mul_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop 3)
  refine (frequently_two_terms.and_eventually (v.and (eventually_gt_atTop (0:ℕ)))).mono ?_
  rintro n ⟨u,s,b⟩
  change 3 < (nextTerm-c)*√(√(n:ℝ)) at s
  linarith only [u,mul_lt_mul_of_pos_right s (show 0 < (n:ℝ) by positivity)]

theorem explicit :
    ∃ᶠ n : ℕ in atTop,
      √((40*√10-112)/27)*n*√(n:ℝ) + 38/1000*n*√(√(n:ℝ)) < (extremalNumber n Q3:ℝ) := by
  rw [← lead_eval]
  exact erdos_576_correction next_lower

#print axioms erdos_576_lower
#print axioms frequently_two_terms
#print axioms erdos_576_correction
#print axioms explicit
end Bounds576
