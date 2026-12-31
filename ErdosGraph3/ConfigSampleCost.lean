import ErdosGraph3.ConfigSamplePrune

/-!
# Total cost at the critical integral slope

Take p such that n^h p = c ≤ 1. A violation on j edges
uses at most hj+t points and has survival probability
p^j. Its scaled contribution has a factor c^j ≤ c².
-/

noncomputable section
namespace Bounds1157.Sample
open Finset Filter Bounds766
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t v : ℕ} {ε c p : ℝ}

def cost (h t s : ℕ) := Rank.count (h+t) (h*s+t) * (s+1)

lemma cost_pos (h t s : ℕ) : 0 < cost h t s :=
  Nat.mul_pos (Rank.count_pos _ _) (Nat.succ_pos _)

lemma one_bound (b : 1 ≤ (n:ℝ)) (a : 0 ≤ p) (q : (n:ℝ)^h*p = c)
    (u : 0 ≤ c) (v : c ≤ 1) (i : 2 ≤ m) (j : m ≤ s) (w : k ≤ h*m+t) :
    (n:ℝ)^k * (p^m * m) ≤ (n:ℝ)^t * c^2 * ↑(s+1 : ℕ) := by
  calc
    _ ≤ (n:ℝ)^(h*m+t) * (p^m * m) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b w) (by positivity)
    _ = (n:ℝ)^t * c^m * m := by
      rw [pow_add,pow_mul,← q,mul_pow]
      ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u v i) (by positivity))
      (by exact_mod_cast (show m ≤ s+1 by omega)) (by positivity) (by positivity)

lemma total_cost (p₀ : 0 ≤ p) (q : (n:ℝ)^h*p = c) (u : 0 ≤ c) (v : c ≤ 1) (y : 0 < n)
    (t s : ℕ) :
    charge h t s (allEdges n (h+t)) p ≤ (cost h t s:ℝ) * (n:ℝ)^t * c^2 := by
  have b : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from y)
  have z : 0 ≤ (n:ℝ)^t * c^2 * ↑(s+1 : ℕ) := by positivity
  have w := Rank.family_sum (V := Fin n) (k := h*s+t)
    (H := violations h t s (allEdges n (h+t))) (r := h+t)
    (by simpa using y) (fun _ i => (Rank.ambient_uniform _ _).sub (mem_bad.mp i).1)
    (fun F i => by
      obtain ⟨_,_,j,l⟩ := mem_bad.mp i
      have := Nat.mul_le_mul_left h j
      omega) (fun F => p^#F * #F) z (fun F i => by
        obtain ⟨_,a,j,l⟩ := mem_bad.mp i
        rw [Fintype.card_fin]
        exact one_bound b p₀ q u v a j l)
  refine w.trans (le_of_eq ?_)
  rw [cost,Nat.cast_mul]
  ring

#print axioms cost_pos
#print axioms one_bound
#print axioms total_cost
end Bounds1157.Sample
