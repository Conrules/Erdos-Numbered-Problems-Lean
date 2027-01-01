import ErdosGraph3.TreeStableObstruction

/-!
# Persistence of packings under a polynomial saving in edit count

The exponent saving η in the number of edits and the arbitrarily
small loss ε in the size of each packing are independent.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

variable {j : ℕ}

variable {η : ℝ}

theorem robust (a : 0 < α) (b : 0 < β) (u : 0 < ε) (y : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S T : Finset V}, Tree e c n S → T ⊆ S → exp (β*n) ≤ #T →
          ∀ {d}, (#(changes T c d):ℝ) < (#T:ℝ)^(3-η) →
            ∀ r, 0 < r → r ≤ k+1 →
              ∃ G, Pack d T (k+1) r G ∧ ((#T:ℝ)^(1-ε))^r ≤ #G := by
  filter_upwards [robust_blockers a b (half_pos u) y,small_binomial a b (half_pos u)] with k f w
  intro n h V I q e c S T v t j d m r i z
  obtain ⟨G,g,l⟩ := pack_block d T z
  have p := (exp_pos _).trans_le j
  refine ⟨G,g,?_⟩
  apply le_of_mul_le_mul_right _ (pow_pos (rpow_pos_of_pos p (ε/2)) r)
  rw [←mul_pow,←rpow_add p,show 1-ε+ε/2 = 1-ε/2 by ring]
  calc
    _ ≤ (#(shadow r G):ℝ) := f n h v t j m i l
    _ ≤ (#G:ℝ)*(k+1).choose r := by exact_mod_cast g.bound
    _ ≤ _ := mul_le_mul_of_nonneg_left (w n h #T j r) (by positivity)

lemma leftover (w : Block d T k 1 (shadow 1 G)) : ¬Has d (T \ G.biUnion id) k := by
  rintro ⟨X,i,j,z⟩
  obtain ⟨E,l,r⟩ := w.2 X (i.trans sdiff_subset) j z
  obtain ⟨Y,f,g⟩ := mem_biUnion.mp l
  obtain ⟨y,h⟩ := mem_powersetCard.mp g
  obtain ⟨x,e⟩ := card_pos.mp (show 0 < #E by omega)
  exact (mem_sdiff.mp (i (r e))).2 (mem_biUnion.mpr ⟨Y,f,y e⟩)

#print axioms robust
#print axioms leftover
end Bounds564.Edits
