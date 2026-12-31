import ErdosGraph3.GapLocalStep

/-!
# A local lemma for two colours

For constraints of size b+1 the choice z = 2b/(b+1)
gives the usual symmetric local lemma criterion with
the number of constraints containing a variable.
-/

noncomputable section
namespace RamseyGaps.Local
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z : ℝ}

lemma colour (sys : System F b d) (a : 0 < z) (u : 2*(d:ℝ) ≤ (2-z)*z^b)
    (S : Finset V) : (good F S).Nonempty := by
  have i : (∅ : Finset V) ∈ good F ∅ := by
    apply mem_good.mpr
    refine ⟨le_rfl,fun B j h => ?_⟩
    have e := sys.size B j
    simp [subset_empty.mp h] at e
  have r : 0 < Count F ∅ := by
    unfold Count
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,i⟩)
  have t := lt_of_lt_of_le (mul_pos (pow_pos a _) r) (expansion sys a u S (empty_subset _))
  exact card_pos.mp (Nat.cast_pos.mp t)

lemma allowance (p : 0 < b) (h : exp 1 * (b+1:ℝ) * d ≤ 2^b) :
    ∃ z : ℝ, 0 < z ∧ 2*(d:ℝ) ≤ (2-z)*z^b := by
  have t : (0:ℝ) < b := by exact_mod_cast p
  have l : (1+1/(b:ℝ))^b ≤ exp 1 := by
    refine (pow_le_pow_left₀ (by positivity)
      (by linarith only [add_one_le_exp (1/(b:ℝ))] : 1+1/(b:ℝ) ≤ exp (1/b)) b).trans ?_
    rw [←exp_nat_mul,mul_one_div,div_self t.ne']
  refine ⟨2*b/(b+1),by positivity,?_⟩
  have g := (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (b+1:ℝ)*d))
  have r : (1+1/(b:ℝ))*(2*b/(b+1:ℝ)) = 2 := by field_simp
  have e : (b+1:ℝ)*(2-2*b/(b+1)) = 2 := by field_simp;ring
  apply le_of_mul_le_mul_left _ (show 0 < (1+1/(b:ℝ))^b*(b+1) by positivity)
  calc
    _ ≤ 2 * 2^b := by linarith only [g,h]
    _ = ((b+1:ℝ)*(2-2*b/(b+1))) *
        (((1+1/(b:ℝ))*(2*b/(b+1)))^b) := by rw [r,e]
    _ = _ := by rw [mul_pow];ring
#print axioms colour
#print axioms allowance
end RamseyGaps.Local
