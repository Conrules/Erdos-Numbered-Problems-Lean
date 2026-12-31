import ErdosGraph3.ShadowComponentReduce

/-!
# A negligible exceptional family for every k

Only o(n²) edges can belong to components of size at
least ⌈k/3⌉. Hence for k ≤ 6 even the uniformity
need not change to enforce linearity. For triples compare
Wu and Peng, doi:10.5281/zenodo.25067086, §§4–5.
Here the zero coefficient for three edges follows
from the row energy estimate at κ = 0.
-/

noncomputable section
namespace Bounds1178.Components
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Single Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r m t : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}

theorem three (p : 1 ≤ h) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ E : Finset (Finset (Fin n)), IsLinear E → Sparse E h 3 →
      (#E:ℝ) ≤ ε*(n:ℝ)^2 := by
  filter_upwards [Many.linear p 0 u] with n v
  intro E i a
  simpa using v E a (to_linear a.shape i)

theorem negligible (p : 3 ≤ r) (q : 3 ≤ k) (s : k ≤ 3*t) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
      (#(largePart H t):ℝ) ≤ ε*(n:ℝ)^2 := by
  have d : 0 < (↑(k-1 : ℕ):ℝ) := by exact_mod_cast (show 0 < k-1 by omega)
  filter_upwards [three (by omega : 1 ≤ r-2) (div_pos u d)] with n v
  intro H a
  obtain ⟨E,_,i,b,w⟩ := omit_large (to_sparse p a) q s
  have c := mul_le_mul_of_nonneg_right (v E i b) d.le
  rw [mul_right_comm (ε / _),div_mul_cancel₀ _ d.ne'] at c
  exact le_trans (by exact_mod_cast w) c

lemma no_repeat [DecidableEq V] (H : Finset (Finset V)) : IsLinear (H \ largePart H 2) := by
  intro e p f q d
  obtain ⟨u,w⟩ := mem_sdiff.mp p
  have b := (mem_sdiff.mp q).1
  by_contra! l
  have g := mem_component.mpr ⟨b,same_of_overlap u b l⟩
  exact w (mem_filter.mpr ⟨u,one_lt_card_iff.mpr ⟨e,f,center u,g,d⟩⟩)

theorem linearize (p : 3 ≤ r) (q : 3 ≤ k) (s : k ≤ 6) (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)), AvoidsK r k H →
      ∃ E ⊆ H, IsLinear E ∧ (#H:ℝ) ≤ (#E:ℝ)+ε*(n:ℝ)^2 := by
  filter_upwards [negligible p q (t := 2) s u] with n f
  intro H a
  refine ⟨H \ largePart H 2,sdiff_subset,no_repeat H,?_⟩
  have w : (#(H \ largePart H 2):ℝ) + #(largePart H 2) = #H := by
    exact_mod_cast card_sdiff_add_card_eq_card (show largePart H 2 ⊆ H from filter_subset _ _)
  linarith only [w,f H a]

#print axioms three
#print axioms negligible
#print axioms no_repeat
#print axioms linearize
end Bounds1178.Components
