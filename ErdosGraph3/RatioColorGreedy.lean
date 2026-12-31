import ErdosGraph3.RatioColorPaint
import ErdosGraph3.RatioColorBudget

/-!
# The reciprocal-product sum pays for the colouring

A step deleting t vertices from an n-vertex graph consumes a
budget of at least t/p(n), measured in units of the clique number.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

lemma charge (v : 0 < n) (h : p n ≤ s*t) (e : k+t = n) :
    (s:ℝ)*budget k + 1 ≤ s*budget n := by
  have u := bill k t
  rw [e] at u
  have r : (p n:ℝ) ≤ s*(t:ℝ) := by exact_mod_cast h
  have b : 0 < (p n:ℝ) := by exact_mod_cast p_pos v
  have l : 1 ≤ (s:ℝ)*((t:ℝ)/p n) := by
    rw [←mul_div_assoc,one_le_div b]
    exact r
  linarith only [l,mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) s)]

theorem greedy [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    ∃ c : ℕ, Paint G S c ∧ (c:ℝ) ≤ G.cliqueNum * budget #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|i
    · subst S
      exact ⟨0,⟨fun _ => 0,by simp,by simp⟩,by simp [budget]⟩
    obtain ⟨T,j,v,w,t⟩ := remove_large G i
    have e := card_sdiff_add_card_eq_card j
    have g : S \ T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset,fun b => by rw [b] at e;omega⟩
    obtain ⟨c,a,l⟩ := ih (S \ T) g
    refine ⟨c+1,fresh a v,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add l le_rfl).trans (charge (card_pos.mpr i) t e)
#print axioms charge
#print axioms greedy
end Bounds627
