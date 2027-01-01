import ErdosGraph3.TreePriceLimit
import ErdosGraph3.HyperRamseyAsymptotic

/-!
# Unrestricted colourings on exactly the same vertex set

Transport the lopsided local-lemma result for triples to the
full binary cube. The number of bits can be as large as the
integer part of k²/6.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

open Bounds86 Bounds562 Finset
variable {m k : ℕ}

lemma transport (h : 2^m < R 3 k) :
    ∃ c : Finset (Cube.Word m) → Bool, ¬Has c univ k := by
  by_contra! a
  apply h.not_ge
  apply upper.mpr
  intro c
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Cube.Word m) ≤ Fintype.card (Fin (2^m)) by
      simp [Cube.Word])
  obtain ⟨S,_,t,z,w⟩ := a (fun E => c (E.map f))
  refine ⟨S.map f,by rw [card_map,t],z,?_⟩
  intro E v p
  obtain ⟨U,i,rfl⟩ := subset_map_iff.mp v
  rw [card_map] at p
  exact w _ i p

theorem unrestricted :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, (m:ℝ) ≤ (k:ℝ)^2/6 →
      ∃ c : Finset (Cube.Word m) → Bool, ¬ Has c univ k := by
  have l := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [log_triples,l.eventually_ge_atTop 1,eventually_gt_atTop (0:ℕ)] with k i j p
  intro m g
  apply transport
  have d := p.trans_le (size_le 3 k)
  have y : (2:ℝ)^m < R 3 k := by
    rw [←log_lt_log_iff (by positivity) (by positivity),log_pow]
    change 1 ≤ log k at j
    linarith only [i,j,mul_le_mul_of_nonneg_right g (log_pos (by norm_num : (1:ℝ) < 2)).le]
  exact_mod_cast y

#print axioms transport
#print axioms unrestricted
end Bounds564.Profile
