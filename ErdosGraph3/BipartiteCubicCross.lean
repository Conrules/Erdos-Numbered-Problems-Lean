import ErdosGraph3.BipartiteCubicShift

/-!
# Covering all pairs from distinct projective classes

The norm is even, and at infinity one simply takes a
quotient of the two unit labels. Only equal first
coordinates need extra colours.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Bounds714.Norm Bounds714.Norm.Project
variable {F K : Type} [Field F] [Field K] [Algebra F K] {σ : K →+* K}
  {q k p m r n s : ℕ}

theorem tone_swap (i : Fˣ) (P Q : Option K × Fˣ) :
    Tone σ i P Q → Tone σ i Q P := by
  rcases P with ⟨(_|x),a⟩ <;> rcases Q with ⟨(_|y),b⟩
  · exact False.elim
  · change 1*b = a/i → i*b = a/1
    rw [one_mul,div_one]
    intro e
    rw [e,mul_comm,div_mul_cancel]
  · change i*a = b/1 → 1*a = b/i
    rw [one_mul,div_one]
    intro e
    rw [← e,mul_comm,mul_div_cancel_right]
  rw [finite_iff,finite_iff,show -y+x = -(-x+y) by ring, mul_comm b a]
  simp only [N,map_neg,neg_mul_neg,imp_self]

theorem tone_full (d : Full σ (label F K)) (P Q : Option K × Fˣ)
    (u : P.1 ≠ Q.1) : ∃ i, Tone σ i P Q := by
  rcases P with ⟨(_|x),a⟩ <;> rcases Q with ⟨(_|y),b⟩
  · exact False.elim (u rfl)
  · refine ⟨a/b,?_⟩
    change 1*b = a/(a/b)
    simp
  · refine ⟨b/a,?_⟩
    change b/a*a = b/1
    simp
  have e : -x+y ≠ 0 := fun w => u (congrArg some (by linear_combination -w))
  obtain ⟨i,h⟩ := d (a*b) _ e
  exact ⟨i,(finite_iff x y i a b).mpr (h.trans (mul_comm _ _))⟩

theorem tone_cross (d : Full σ (label F K)) : Cross (Tone (F:=F) σ) :=
  ⟨tone_swap,tone_full d,tone_free σ⟩

#print axioms tone_swap
#print axioms tone_full
#print axioms tone_cross
end Bounds558.Cubic
