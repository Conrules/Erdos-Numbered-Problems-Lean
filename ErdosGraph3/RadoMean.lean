import ErdosGraph3.RadoMoments

/-!
# Using the mean shortfall in an affine induction

The conclusion holds for any real slope W and intercept M valid at
the preceding independence bound. In particular, we can use different
slopes even at the same bound. No minimum degree vertex is selected.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ} {W M : ℝ}

theorem Limited.averaged (h : Limited G (k+1) s)
    (ih : ∀ t : Finset V, Limited G k t → (deficit G k t : ℝ) + W * #t ≤ M) :
    (#s : ℝ) * ((deficit G (k+1) s : ℝ) + (W+2) * #s) +
      ∑ x ∈ s, (shortfall G (k+1) s x : ℝ)^2 ≤
    (#s : ℝ) * (M + W * (2*((k : ℝ)+1)+1) + 8*(k+1)+2) +
      (4*((k : ℝ)+1)+1-W) * deficit G (k+1) s := by
  let b := shortfall G (k+1) s
  let z := fun x => ∑ y ∈ s \ leftOver G x s, b y
  have pt : ∀ x ∈ s, (deficit G (k+1) s : ℝ) + (W+2) * #s + W*b x ≤
      M + W * (2*((k : ℝ)+1)+1) + 8*(k+1)+2 + (2*((k : ℝ)+1))*b x + z x := by
    intro x hx
    have cut : (deficit G (k+1) s : ℝ) + 2 * #s ≤
        (deficit G k (leftOver G x s) : ℝ) + 8*(k+1)+2 + 2*(k+1)*(b x : ℝ) + z x := by
      exact_mod_cast h.delete_at hx
    have sz : (#(leftOver G x s) : ℝ) + 2*(k+1)+1 = (#s : ℝ) + b x := by
      have eq : #(leftOver G x s) + 2*(k+1)+1 = #s + b x := by
        have t : degree G x s + b x = 2*(k+1) := h.shortfall_add x
        have := left_card G hx
        omega
      exact_mod_cast eq
    linarith only [cut,congrArg (fun n => W*n) sz,ih _ (h.left hx)]
  have r := sum_le_sum pt
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,← mul_sum] at r
  have e : (∑ x ∈ s, (b x : ℝ)) = deficit G (k+1) s := by
    exact_mod_cast h.total
  have d : (∑ x ∈ s, (z x : ℝ)) + (∑ x ∈ s, (b x : ℝ)^2) =
      (2*((k : ℝ)+1)+1)*(deficit G (k+1) s : ℝ) := by
    exact_mod_cast h.second_moment
  rw [e] at r
  linarith only [d,r]

theorem Limited.variance (h : Limited G k s) {a : ℝ}
    (e : (deficit G k s : ℝ) = a * #s) :
    (#s : ℝ) * a^2 ≤ ∑ x ∈ s, (shortfall G k s x : ℝ)^2 := by
  let b := shortfall G k s
  have r : (∑ x ∈ s, (b x : ℝ)) = a * #s := by
    rw [← e]
    exact_mod_cast h.total
  have t : ∀ x ∈ s, 2*a*(b x : ℝ) ≤ (b x : ℝ)^2 + a^2 :=
    fun x _ => by linarith only [sq_nonneg ((b x : ℝ)-a)]
  have z := sum_le_sum t
  rw [← mul_sum,r,sum_add_distrib,sum_const,nsmul_eq_mul] at z
  linarith only [z]

theorem Limited.mean (h : Limited G (k+1) s) (hs : 0 < #s)
    (ih : ∀ t : Finset V, Limited G k t → (deficit G k t : ℝ) + W * #t ≤ M) :
    ∃ a : ℝ, 0 ≤ a ∧ (deficit G (k+1) s : ℝ) = a * #s ∧
      (W+2+a) * #s + a^2 ≤ M + W * (2*((k : ℝ)+1)+1) + 8*(k+1)+2 +
        (4*((k : ℝ)+1)+1-W)*a := by
  have pos : 0 < (#s : ℝ) := by exact_mod_cast hs
  let a := (deficit G (k+1) s : ℝ) / #s
  have e : (deficit G (k+1) s : ℝ) = a * #s := (div_mul_cancel₀ _ pos.ne').symm
  refine ⟨a,div_nonneg (Nat.cast_nonneg _) pos.le,e,?_⟩
  apply le_of_mul_le_mul_left _ pos
  have r := h.averaged ih
  rw [e] at r
  linarith only [r,h.variance e]

#print axioms Limited.averaged
#print axioms Limited.mean
end Bounds112
