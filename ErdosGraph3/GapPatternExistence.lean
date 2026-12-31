import ErdosGraph3.GapPatternStep

/-!
# A local lemma with many forbidden patterns

A bound on the number of forbidden subsets replaces the two
monochromatic patterns in the earlier counting argument.
-/

noncomputable section
namespace RamseyGaps.Pattern
open Finset Real
open RamseyGaps.Local (System active)
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z M : ℝ}
  {C : Finset V → Finset (Finset V)}

lemma colour (sys : System F b d) (bound : ∀ B ∈ F, (#(C B):ℝ) ≤ M)
    (v : 0 ≤ M) (a : 0 < z) (u : M*(d:ℝ) ≤ (2-z)*z^b)
    (S : Finset V) : (good C F S).Nonempty := by
  have i : (∅ : Finset V) ∈ good C F ∅ := by
    apply mem_good.mpr
    refine ⟨le_rfl,fun B j h => ?_⟩
    have e := sys.size B j
    simp [subset_empty.mp h] at e
  have r : 0 < Count C F ∅ := by
    unfold Count
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,i⟩)
  have t := lt_of_lt_of_le (mul_pos (pow_pos a _) r) (expansion sys bound v a u S (empty_subset _))
  exact card_pos.mp (Nat.cast_pos.mp t)

lemma allowance (p : 0 < b) (v : 0 ≤ M)
    (h : exp 1 * (b+1:ℝ) * d * M ≤ 2^(b+1)) :
    ∃ z : ℝ, 0 < z ∧ M*(d:ℝ) ≤ (2-z)*z^b := by
  have t : (0:ℝ) < b := by exact_mod_cast p
  have l : (1+1/(b:ℝ))^b ≤ exp 1 := by
    refine (pow_le_pow_left₀ (by positivity)
      (by linarith only [add_one_le_exp (1/(b:ℝ))] : 1+1/(b:ℝ) ≤ exp (1/b)) b).trans ?_
    rw [←exp_nat_mul,mul_one_div,div_self t.ne']
  refine ⟨2*b/(b+1),by positivity,?_⟩
  have g := (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (b+1:ℝ)*d*M))
  have r : (1+1/(b:ℝ))*(2*b/(b+1:ℝ)) = 2 := by field_simp
  have e : (b+1:ℝ)*(2-2*b/(b+1)) = 2 := by field_simp;ring
  apply le_of_mul_le_mul_left _ (show 0 < (1+1/(b:ℝ))^b*(b+1) by positivity)
  rw [pow_succ] at h
  calc
    _ ≤ 2 * 2^b := by linarith only [g,h]
    _ = ((b+1:ℝ)*(2-2*b/(b+1))) *
        (((1+1/(b:ℝ))*(2*b/(b+1)))^b) := by rw [r,e]
    _ = _ := by rw [mul_pow];ring

theorem local_lemma (sys : System F b d) (bound : ∀ B ∈ F, (#(C B):ℝ) ≤ M)
    (p : 0 < b) (v : 0 ≤ M) (h : exp 1 * (b+1:ℝ) * d * M ≤ 2^(b+1)) (S : Finset V) :
    (good C F S).Nonempty := by
  obtain ⟨z,a,u⟩ := allowance p v h
  exact colour sys bound v a u S
#print axioms colour
#print axioms allowance
#print axioms local_lemma
end RamseyGaps.Pattern
