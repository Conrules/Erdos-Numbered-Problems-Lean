import ErdosGraph3.GapTraceDegree
import ErdosGraph3.GapSpencerCoarse

/-!
# A large closed neighbourhood in each colour

In a colouring on at least 2^(k/2) vertices with no
monochromatic (k+1)-clique, some vertex has closed red
degree strictly larger than one twenty-fourth of the order.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

theorem heavy (g : Avoid G S k k) (q : 0 < k) (u : 2^((k:ℝ)/2) ≤ (#S:ℝ)) :
    ∃ x ∈ S, #S < 24 * #(ball G S x) := by
  have p : (0:ℝ) < k := by exact_mod_cast q
  have i : 0 < (#S:ℝ) := lt_of_lt_of_le (by positivity) u
  have h := log_le_log (by positivity) u
  rw [log_rpow (by norm_num)] at h
  by_contra! b
  have l : ∀ x ∈ S, (#(ball G S x):ℝ) ≤ 1/24 * #S := by
    intro x j
    have v := (Nat.cast_le (α := ℝ)).mpr (b x j)
    push_cast at v
    linarith only [v]
  have w := log_size g (card_pos.mp (Nat.cast_pos.mp i))
    (by norm_num : (0:ℝ) < 1/23) (by norm_num) (by norm_num) l
  linarith only [h,w,mul_lt_mul_of_pos_left numeric p]

lemma wide (q : 0 < k) (y : 24 * diag k ≤ #S) :
    2^((k:ℝ)/2) ≤ (#S:ℝ) := by
  have h : (24:ℝ) * diag k ≤ #S := by exact_mod_cast y
  linarith only [Spencer.all_orders q,h,Nat.cast_nonneg (α := ℝ) (diag k)]
#print axioms heavy
#print axioms wide
end RamseyGaps.Trace
