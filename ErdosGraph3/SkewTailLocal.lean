import ErdosGraph3.SkewTailCount

/-!
# Balancing a sparse family of sets

The degree parameter counts the constraints containing a fixed
variable. Both colours exceed the required fraction on each constraint.
-/

noncomputable section
namespace Bounds563.Tail
open Finset Real Bounds563.Entropy RamseyGaps
open scoped Classical

variable {V : Type} {B S T U : Finset V} {x y : V}
  {m n k b d : ℕ} {α p q c : ℝ}

lemma criterion (a : 0 ≤ α) (q : α ≤ 1/2) (u : 0 < b)
    {F : Finset (Finset V)} (sys : Local.System F b d)
    (h : 2*exp 1 * (b+1:ℝ) * d ≤ exp ((b+1:ℝ)*rate α))
    (S : Finset V) : (Pattern.good (bad α) F S).Nonempty := by
  let M := 2 * exp ((b+1:ℝ) * binEntropy α)
  have v : ∀ B ∈ F, (#(bad α B):ℝ) ≤ M := by
    intro B i
    have w := count_bad B a q
    rw [sys.size B i,Nat.cast_add,Nat.cast_one] at w
    exact w
  refine Pattern.local_lemma sys v u (by unfold M;positivity) ?_ S
  unfold M
  calc
    _ = 2*exp 1 * (b+1:ℝ) * d * exp ((b+1:ℝ) * binEntropy α) := by ring
    _ ≤ exp ((b+1:ℝ)*rate α) * exp ((b+1:ℝ) * binEntropy α) :=
      mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = _ := by
      rw [←exp_add,←mul_add,rate,sub_add_cancel,←Nat.cast_one (R := ℝ),←Nat.cast_add,
        exp_nat_mul,exp_log (by norm_num)]

theorem local_balance (a : 0 ≤ α) (q : α ≤ 1/2) (u : 0 < b)
    {F : Finset (Finset V)} (sys : Local.System F b d)
    (h : 2*exp 1 * (b+1:ℝ) * d ≤ exp ((b+1:ℝ)*rate α))
    (S : Finset V) : ∃ T ⊆ S, ∀ B ∈ F, B ⊆ S →
      α * #B < (#(T ∩ B):ℝ) ∧ α * #B < (#(B \ T):ℝ) := by
  obtain ⟨T,i⟩ := criterion a q u sys h S
  obtain ⟨j,w⟩ := Pattern.mem_good.mp i
  exact ⟨T,j,fun B r s => both (w B r s)⟩
#print axioms criterion
#print axioms local_balance
end Bounds563.Tail
