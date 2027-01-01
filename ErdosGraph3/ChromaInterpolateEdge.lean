import ErdosGraph3.ChromaLocalConverse
import ErdosGraph3.ChromaRamseyCoreGain

/-!
# Reversing the edge bound near twice the chromatic number

For order n and chromatic number k+1, the separator
bound can be written as 2m ≥ 2k² − u(u+1), where u = 2k−n.
A logarithmic saving in the order consequently requires only
a squared logarithmic saving in the edge budget.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

variable [Fintype V]

lemma mass_le_total (G : SimpleGraph V) (S : Finset V) :
    mass G S ≤ #G.edgeFinset := by
  rw [mass,edgeFinset_card,edgeFinset_card]
  exact Fintype.card_le_of_embedding (Copy.induce G (S : Set V)).mapEdgeSet

theorem parabola (h : Critical G S k) :
    2*(k:ℝ)^2 ≤ 2*(#G.edgeFinset:ℝ) + (2*k-#S)*(2*k-#S+1) := by
  obtain ⟨t,w⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ #S from h.long)
  have i : (#S:ℝ)*(k+t) ≤ 2*(#G.edgeFinset:ℝ) + 2*t*(t+1) := by
    exact_mod_cast (Separator.near_complete h w).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (mass_le_total G S)) _)
  rw [w] at i ⊢
  push_cast at i ⊢
  linarith only [i]

theorem save (h : Critical G S k) (p : 0 < a)
    (u : 2*(#G.edgeFinset:ℝ) + a*(a+1) ≤ 2*(k:ℝ)^2) :
    (#S:ℝ) ≤ 2*k-a := by
  have m : (#S:ℝ)*k ≤ 2*(#G.edgeFinset:ℝ) := by exact_mod_cast h.total
  have t : (#S:ℝ)*k < (2*k)*k := by linarith only [u,m,mul_pos p (show 0 < a+1 by positivity)]
  have z : (#S:ℝ) < 2*k := lt_of_mul_lt_mul_right t (Nat.cast_nonneg _)
  by_contra! q
  have r : 2*(k:ℝ)-#S < a := by linarith only [q]
  have f := mul_lt_mul_of_pos_right r (show 0 < 2*(k:ℝ)-#S+1 by linarith only [z])
  have g := mul_lt_mul_of_pos_left r p
  linarith only [parabola h,u,f,g]

#print axioms mass_le_total
#print axioms parabola
#print axioms save
end Bounds87.Dense
