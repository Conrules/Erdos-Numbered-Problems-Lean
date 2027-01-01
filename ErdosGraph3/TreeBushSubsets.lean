import ErdosGraph3.TreeBushEntropy
import ErdosGraph3.TreeBushGrowth

/-!
# A hereditary obstruction at quadratic depth

At depth n at least a positive constant times k², every subset
with exp(βn) leaves contains a monochromatic (k+1)-set, for any
fixed β > 0 and all large enough k. There is no density assumption
on the chosen set beyond this exponential size.
-/

noncomputable section
namespace Bounds564
open Finset Bounds86
open scoped Classical

variable {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
  {L R S T U X Y : Finset V} {m n h k j a b : ℕ} {f : I → Bool} {z : Bool}

variable {i j d : ℕ} {x y p : V}

open Profile Real

open Filter
variable {α β δ ε t : ℝ}

lemma short_rank (a : 0 < α) (p : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n → (rank k:ℝ) ≤ δ*n := by
  filter_upwards [rate.eventually (gt_mem_nhds (mul_pos a p)),
    eventually_gt_atTop (0:ℕ)] with k i j
  intro n h
  have b := mul_le_mul_of_nonneg_left i.le (sq_nonneg (k:ℝ))
  rw [mul_one_div] at b
  linarith only [b,rank_le j,mul_le_mul_of_nonneg_left h p.le]

theorem sparse_bound (a : 0 < α) (b : 0 < β) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S T : Finset V}, Tree e c n S → T ⊆ S → ¬Has c T (k+1) → log #T < β*n := by
  obtain ⟨δ,p,w⟩ := small_volume (half_pos b)
  filter_upwards [short_rank a p,eventually_ge_atTop (2:ℕ)] with k i j
  intro n h V I d e c S T g u v
  have z : 0 < k := by omega
  have l : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) h
  have t := w n _ (i n h)
  rcases T.eq_empty_or_nonempty with f|f
  · rw [f,card_empty,Nat.cast_zero,log_zero]
    exact mul_pos b l
  have s := g.cover u (no_height v j)
  have q := log_le_log (Nat.cast_pos.mpr (card_pos.mpr f)) (Nat.cast_le.mpr s)
  linarith only [q,t,mul_pos b l]

theorem large_subset (a : 0 < α) (b : 0 < β) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {c : Finset (Cube.Word n) → Bool} {T : Finset (Cube.Word n)},
        Cube.LocalRule c → exp (β*n) ≤ #T → Has c T (k+1) := by
  filter_upwards [sparse_bound a b] with k w
  intro n h c T f u
  by_contra g
  have j := w n h f.tree (subset_univ T) g
  have l := log_le_log (exp_pos _) u
  rw [log_exp] at l
  exact j.not_ge l

#print axioms short_rank
#print axioms sparse_bound
#print axioms large_subset
end Bounds564
