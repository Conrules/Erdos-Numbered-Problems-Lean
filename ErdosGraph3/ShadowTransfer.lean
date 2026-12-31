import ErdosGraph3.ShadowCross
import ErdosGraph3.ShadowFiber
import ErdosGraph3.ShadowPrune
import ErdosGraph3.RainbowSquareClean
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# From Erdős 1178 to Erdős 810

The (7,4) case of Brown–Erdős–Sós follows from a uniform
o(n²) bound for the rainbow-square problem. This uniform
hypothesis is stronger in quantifier form than negating
the existence of positive density at every large order.
The reduction already lands among proper colourings, with
a linear loss in the number of edges.
-/

noncomputable section
namespace Bounds1178
open Finset SimpleGraph Bounds810
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)}
  {e f g j S : Finset V} {x y z u v w i a b c d : V} {n : ℕ}

theorem edge_count [Fintype V] (h : BES H) (k : Linear H) :
    (graph H).edgeSet.ncard = 3*#H := by
  have t := ordered_count h k
  rw [cell_count] at t
  omega

theorem transfer [Fintype V] (h : BES H) :
    ∃ (G : SimpleGraph V) (c : V → V → V), Proper G c ∧ Rainbow G c ∧
      6*#H ≤ 2*G.edgeSet.ncard + 3*Fintype.card V := by
  obtain ⟨F,s,k,m⟩ := linearize h
  refine ⟨graph F,mate F,proper k,rainbow (h.mono s) k,?_⟩
  rw [edge_count (h.mono s) k]
  omega

open Filter

def SparseRainbow : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n))
    (c : Fin n → Fin n → Fin n), Proper G c → Rainbow G c →
    (G.edgeSet.ncard:ℝ) ≤ ε * n^2

def SparseTriples : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
    BES H → (#H:ℝ) ≤ ε * n^2

theorem implication (s : SparseRainbow) : SparseTriples := by
  intro ε p
  obtain ⟨N,t⟩ := exists_nat_gt (1 / ε)
  filter_upwards [s ε p,eventually_ge_atTop N] with n a b
  intro H h
  obtain ⟨G,c,k,r,v⟩ := transfer h
  rw [Fintype.card_fin] at v
  have w : 6*(#H:ℝ) ≤ 2*G.edgeSet.ncard + 3*n := by exact_mod_cast v
  have l := (div_le_iff₀ p).mp (t.le.trans (Nat.cast_le.mpr b))
  linarith only [w,a G c k r,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    Nat.cast_nonneg n (α := ℝ)]

/-- Positive density at all sufficiently large orders transfers
with any fixed factor smaller than three. -/
theorem dense {p q : ℝ} (d : q < 3*p)
    (s : ∀ᶠ n : ℕ in atTop, ∃ H : Finset (Finset (Fin n)),
      BES H ∧ p * n^2 ≤ (#H:ℝ)) :
    ∀ᶠ n : ℕ in atTop, ∃ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      q * n^2 ≤ (G.edgeSet.ncard:ℝ) ∧ Rainbow G c := by
  have u : 0 < 3*p - q := sub_pos.mpr d
  obtain ⟨N,t⟩ := exists_nat_gt (2 / (3*p-q))
  filter_upwards [s,eventually_ge_atTop N] with n a b
  obtain ⟨H,h,m⟩ := a
  obtain ⟨G,c,_,r,v⟩ := transfer h
  rw [Fintype.card_fin] at v
  have w : 6*(#H:ℝ) ≤ 2*G.edgeSet.ncard + 3*n := by exact_mod_cast v
  have l := (div_le_iff₀ u).mp (t.le.trans (Nat.cast_le.mpr b))
  refine ⟨G,c,?_,r⟩
  linarith only [w,m,mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    Nat.cast_nonneg n (α := ℝ)]

#print axioms dense
#print axioms edge_count
#print axioms transfer
#print axioms implication
end Bounds1178
