import ErdosGraph3.CubeCalibration

/-!
# Robust estimates on faces for additive state rules

A face can fail because of unstable decisions, edits, or full
squares. The three effects are kept separate. The cost of the
unstable decisions uses only the terminal dimension.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {M : Type*} [AddCommMonoid M] {D : Gauge M} {k N B m : ℕ} {ρ r : ℝ}
  {V : Type} [LinearOrder V] [Fintype V] {I J : Finset V} {a : ArrayOf V M}
  {f g : Rules V} {bad : ArrayOf V Prop}

/-- The state representation on the face can vary with the
assignment of bits outside J. -/
def Gauge.Local (D : Gauge M) (ρ : ℝ) (k : ℕ) (r : ℝ) (J : Finset V)
    (g : Rules V) (bad : ArrayOf V Prop) :=
  ∀ x, ∃ a, D.Layer k r J a ∧ D.Stable ρ J a (pin J g x) (pinBad J bad x)

omit [Fintype V] in
theorem Gauge.Stable.local_of_exact (s : D.Stable ρ I a g bad)
    (l : D.Layer k 0 I a) (u : J ⊆ I) (hr : 0 ≤ r) : D.Local ρ k r J g bad :=
  fun x => ⟨_,l.exact_face u x hr,s.pin u x⟩

theorem Gauge.Bound.score (e : D.Bound ρ N B k m r) (size : J.card = m)
    (f : Rules V) (b : Blind J g) (s : D.Local ρ k r J g bad) (x : Finset V) :
    (∑ i ∈ J, credit N B (pin J f x) (pinBad J bad x) i) ≤
      allowance k * J.card + (N : ℝ) * J.card * ind (somewhere J (defect J f g) x) := by
  by_cases t : somewhere J (defect J f g) x
  · rw [ind,if_pos t,mul_one]
    have w := sum_le_sum (s := J) (fun i _ => credit_le N B (pin J f x) (pinBad J bad x) i)
    rw [sum_const,nsmul_eq_mul,mul_comm] at w
    exact w.trans (le_add_of_nonneg_left (mul_nonneg (allowance_nn k) (Nat.cast_nonneg _)))
  · rw [ind,if_neg t,mul_zero,add_zero]
    obtain ⟨u,q⟩ := no_defect t
    obtain ⟨y,l,h⟩ := s x
    have c (i : V) (hi : i ∈ J) :
        credit N B (pin J f x) (pinBad J bad x) i =
          credit N B (pin J g x) (pinBad J bad x) i := by
      unfold credit bias
      rw [u i hi]
    rw [sum_congr rfl c]
    exact e size l h (b.pin Subset.rfl x) (square_copy q u)

theorem Gauge.Bound.face_bound (e : D.Bound ρ N B k m r) (size : J.card = m)
    (f : Rules V) (b : Blind J g) (s : D.Local ρ k r J g bad) :
    (∑ i ∈ J, credit N B f bad i) ≤
      allowance k * J.card + penalty N m *
        ((∑ i ∈ J, err f g i) + pairs (sqRate f) J) := by
  have w := (uniform V).mono (e.score size f b s)
  rw [mean_credit,(uniform V).add,(uniform V).const,(uniform V).left] at w
  have t := (face_union J (defect J f g)).trans
    (mul_le_mul_of_nonneg_left (defect_total J f g) (by positivity))
  rw [penalty,←size,mul_assoc ((N : ℝ)*J.card)]
  exact w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (by positivity)))

#print axioms Gauge.Stable.local_of_exact
#print axioms Gauge.Bound.face_bound
end Bounds86
