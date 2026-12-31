import ErdosGraph3.PartiteMatrixBound

/-!
# A centred cubic moment for the two-by-three submatrix problem

Centre the row sizes at one, retaining the linear correction
in the third falling factorial. Truncation at zero costs nothing
in the cubic identity.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d : ℝ}

lemma centred (n : ℕ) : (n-1)^3 = n.descFactorial 3 + (n-1) := by
  match n with
  | 0 | 1 => decide
  | n+2 =>
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.add_sub_cancel,
      Nat.sub_zero,show n+2-1 = n+1 by omega]
    ring

lemma desc (n : ℕ) : (n.descFactorial 3:ℝ) = (n:ℝ)^3 - 3*(n:ℝ)^2 + 2*(n:ℝ) := by
  match n with
  | 0 | 1 => norm_num [Nat.descFactorial]
  | n+2 =>
    simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.add_sub_cancel,
      Nat.sub_zero,show n+2-1 = n+1 by omega]
    push_cast
    ring

theorem excess (h : Free P R C 2 3) :
    ∃ S : ℕ, entries P R C ≤ S + #R ∧ S^3 ≤ (#R)^2 * ((#C).descFactorial 3 + S) := by
  let f := fun i => #(row P C i) - 1
  refine ⟨∑ i ∈ R, f i,?_,?_⟩
  · have e : entries P R C ≤ ∑ i ∈ R, (f i+1) :=
      sum_le_sum fun _ _ => by unfold f; omega
    simpa [sum_add_distrib] using e
  · have e : ∑ i ∈ R, (f i)^3 ≤ (#C).descFactorial 3 + ∑ i ∈ R, f i := by
      simp only [f,centred,sum_add_distrib,Nat.descFactorial_eq_factorial_mul_choose,
        ← Finset.mul_sum]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h.moment) _
    exact (pow_sum_le_card_mul_sum_pow (f := f) (s := R) (fun _ _ => Nat.zero_le _) 2).trans
      (Nat.mul_le_mul_left _ e)

#print axioms centred
#print axioms desc
#print axioms excess
end Bounds714.Cubic
