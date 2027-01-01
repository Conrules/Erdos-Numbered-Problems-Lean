import ErdosGraph3.TreeEditsPacking

/-!
# Almost optimal exponents for packings at every uniformity

For two sets to intersect in fewer than r points, the families of
r-subsets they contain must be disjoint. The bound below loses at
most εr in the exponent of the retained vertex count, uniformly in r.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

lemma small_binomial (a : 0 < α) (b : 0 < β) (u : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ m : ℕ, exp (β*n) ≤ m → ∀ r : ℕ, ((k+1).choose r:ℝ) ≤ ((m:ℝ)^ε)^r := by
  filter_upwards [Bounds562.Rado.absorb (show 0 < ε*β*α by positivity) 1] with k i
  intro n h m t r
  have l := log_le_log (exp_pos _) t
  rw [log_exp] at l
  have p := (exp_pos _).trans_le t
  calc
    _ ≤ ((k:ℝ)+1)^r := by exact_mod_cast Nat.choose_le_pow (k+1) r
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      rw [rpow_def_of_pos p,←log_le_iff_le_exp (by positivity)]
      linarith only [log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ)+1),
        mul_le_mul_of_nonneg_right i (Nat.cast_nonneg (α := ℝ) k),
        mul_le_mul_of_nonneg_left h (show 0 ≤ ε*β by positivity),
        mul_le_mul_of_nonneg_left l u.le]

theorem many (a : 0 < α) (b : 0 < β) (u : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S T : Finset V}, Tree e c n S → T ⊆ S → exp (β*n) ≤ #T →
          ∀ r, 0 < r → r ≤ k+1 →
            ∃ G, Pack c T (k+1) r G ∧ ((#T:ℝ)^(1-ε))^r ≤ #G := by
  filter_upwards [all_blockers a b (half_pos u),small_binomial a b (half_pos u)] with k f w
  intro n h V I q e c S T v t j r i y
  obtain ⟨G,g,l⟩ := pack_block c T y
  have p := (exp_pos _).trans_le j
  refine ⟨G,g,?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos (rpow_pos_of_pos p (ε/2)) r)
  rw [←mul_pow,←rpow_add p,show 1-ε+ε/2 = 1-ε/2 by ring]
  calc
    _ ≤ (#(shadow r G):ℝ) := f n h v t j i l
    _ ≤ (#G:ℝ)*(k+1).choose r := by exact_mod_cast g.bound
    _ ≤ _ := mul_le_mul_of_nonneg_left (w n h #T j r) (by positivity)

theorem triple_disjoint (a : 0 < α) (b : 0 < β) (u : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S T : Finset V}, Tree e c n S → T ⊆ S → exp (β*n) ≤ #T →
          ∃ G, Pack c T (k+1) 3 G ∧ (#T:ℝ)^(3-ε) ≤ #G := by
  filter_upwards [many a b (show 0 < ε/3 by positivity),eventually_ge_atTop (2:ℕ)] with k w j
  intro n h V I q e c S T v t i
  obtain ⟨G,g,l⟩ := w n h v t i 3 (by decide) (by omega)
  refine ⟨G,g,?_⟩
  rw [show 3-ε = (1-ε/3)*(3:ℕ) by push_cast; ring,rpow_mul_natCast (by positivity)]
  exact l

#print axioms triple_disjoint
#print axioms small_binomial
#print axioms many
end Bounds564.Edits
