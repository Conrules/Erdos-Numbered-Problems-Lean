import ErdosGraph3.SkewEntropyPrice
import ErdosGraph3.GapPatternExistence

/-!
# A tilted measure on the small patterns

The α-biased product measure gives every red subset of density at
most α a probability of at least exp(−|B| H(α)).
-/

noncomputable section
namespace Bounds563.Tail
open Finset Real Bounds563.Entropy RamseyGaps
open scoped Classical

variable {V : Type} {B S T U : Finset V} {x y : V}
  {m n k b d : ℕ} {α p q c : ℝ}

def small (α : ℝ) (B : Finset V) :=
  B.powerset.filter fun T => (#T:ℝ) ≤ α * #B

lemma mem_small : T ∈ small α B ↔ T ⊆ B ∧ (#T:ℝ) ≤ α * #B := by
  simp only [small,mem_filter,mem_powerset]

lemma total (B : Finset V) (p : ℝ) :
    ∑ T ∈ B.powerset, p^#T * (1-p)^#(B \ T) = 1 := by
  simpa only [prod_const,
    show p+(1-p) = 1 by ring,one_pow] using
    (prod_add (fun _ : V => p) (fun _ => 1-p) B).symm

lemma pattern_probability (a : 0 < α) (b : α ≤ 1/2) (h : T ∈ small α B) :
    exp (-(#B:ℝ) * binEntropy α) ≤ α^#T * (1-α)^#(B \ T) := by
  obtain ⟨j,w⟩ := mem_small.mp h
  have g : 0 < 1-α := by linarith
  have t := log_le_log a (show α ≤ 1-α by linarith)
  rw [←log_le_log_iff (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_pow,log_pow,card_sdiff_of_subset j,
    Nat.cast_sub (card_le_card j),log_form]
  linarith only [mul_le_mul_of_nonneg_right w (sub_nonneg.mpr t)]
#print axioms total
#print axioms pattern_probability
end Bounds563.Tail
