import ErdosGraph3.ThetaPathRelax

/-!
# A finite theta bound with an explicit leading coefficient

For t at least two and 8(t−1)n at least 125t² the extremal
number is at most (t(t−1))^(1/3) n^(4/3)/2 plus 5tn/2.
The nonnegative part on the left is natural subtraction.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {t n e k : ℕ} {H : SimpleGraph (Fin k)}

lemma solve_test (ht : 0 < t) (hn : 125*t^2 ≤ 8*(t-1)*n)
    (h : ∀ r : ℝ, 5*(t:ℝ) ≤ 2*r → Test t r n e) :
    (2*e - 5*t*n)^3 ≤ (t-1)*t*n^4 := by
  have p : 0 < n := by
    by_contra! f
    have z : n = 0 := by omega
    rw [z,mul_zero] at hn
    exact (show 0 < 125*t^2 by positivity).not_ge hn
  let u := 2*e - 5*t*n
  by_cases j : 5*t*n ≤ 2*u
  · have m : (u:ℝ) = 2*(e:ℝ)-5*t*n := by
      have f : 5*t*n ≤ 2*e := by
        have w : 0 < 5*t*n := by positivity
        unfold u at j
        omega
      unfold u
      rw [Nat.cast_sub f]
      push_cast
      rfl
    have np : 0 < (n:ℝ) := by positivity
    let r := (u:ℝ)/n
    have a : r*n = (u:ℝ) := div_mul_cancel₀ _ np.ne'
    have w : 5*(t:ℝ) ≤ 2*r := by
      apply (mul_le_mul_iff_left₀ np).mp
      rw [mul_assoc (2 : ℝ),a]
      exact_mod_cast j
    have f := h r w
    unfold Test at f
    have b : r^3*n ≤ ((t-1 : ℕ) : ℝ)*t*(n:ℝ)^2 := by
      linarith only [f,congrArg (fun z => z*r^2) (a.trans m)]
    have d : (u:ℝ)^3 ≤ ((t-1 : ℕ) : ℝ)*t*(n:ℝ)^4 := by
      rw [← a]
      linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (n:ℝ))]
    exact_mod_cast d
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8 by decide)
  calc
    8*u^3 = (2*u)^3 := by ring
    _ ≤ (5*t*n)^3 := Nat.pow_le_pow_left (le_of_not_ge j) 3
    _ = 125*t^2 * (t*n^3) := by ring
    _ ≤ (8*(t-1)*n) * (t*n^3) := Nat.mul_le_mul_right _ hn
    _ = _ := by ring

theorem cubic_bound (ht : 0 < t) (hn : 125*t^2 ≤ 8*(t-1)*n)
    (e : 0 < H.edgeSet.ncard) (sub : H ⊑ theta t) :
    (2*extremalNumber n H - 5*t*n)^3 ≤ (t-1)*t*n^4 :=
  solve_test ht hn fun _ w => linear_bound ht e sub w n

theorem numbered (t : ℕ) : ∃ H : SimpleGraph (Fin (2+2*t)),
    H.edgeSet.ncard = 3*t ∧ Nonempty (H ≃g theta t) := by
  let f : Vert t ≃ Fin (2+2*t) :=
    Fintype.equivOfCardEq (by rw [theta_order,Fintype.card_fin])
  refine ⟨(theta t).map f.toEmbedding,?_,⟨(Iso.map f (theta t)).symm⟩⟩
  rw [edgeSet_map,Set.ncard_image_of_injective _ f.toEmbedding.sym2Map.injective,theta_size]

theorem extremal_theta (ht : 0 < t) (hn : 125*t^2 ≤ 8*(t-1)*n) :
    (2*extremalNumber n (theta t) - 5*t*n)^3 ≤ (t-1)*t*n^4 := by
  obtain ⟨H,e,⟨f⟩⟩ := numbered t
  rw [← extremalNumber_congr_right f]
  exact cubic_bound ht hn (by rw [e]; omega) f.isContained

#print axioms solve_test
#print axioms cubic_bound
#print axioms numbered
#print axioms extremal_theta
end Bounds766.Theta
