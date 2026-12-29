import ErdosGraph3.ForcingOrder
import Mathlib.Tactic.NormNum

/-!
# Strict increase for the variable-pattern question in Erdős 766

This proves the whole assertion called erdos_766.parts.ii
in Formal Conjectures. The result is finite and includes all
feasible edge counts. For arbitrary a < b the exact condition
for a strict increase is k ≤ n and a ≤ k.choose 2. Equality
in the additive bound is possible when k = n.

The one-edge argument and an earlier Lean verification were
reported by mnn31 on 2026-11-23 at
https://github.com/google-deepmind/formal-conjectures/issues/8201 .
Here we trace all lost edges at once and also classify
strictness outside the interval asked for.

The distinct question about the minimum of the extremal
numbers of fixed patterns is treated separately.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

open Filter

theorem impossible (h : n < k ∨ k.choose 2 < l) :
    forcingNumber n k l = n.choose 2 + 1 := by
  refine le_antisymm (forcing_le fun G w => ?_) ?_
  · have := cap G
    omega
  by_contra! bad
  obtain ⟨G,_,e⟩ := choose_edges (H := (⊤ : SimpleGraph (Fin n)))
    (l := forcingNumber n k l) (by rw [full]; omega)
  obtain ⟨H,hH,⟨f⟩⟩ := forcing_spec _ _ _ G e
  have le : k ≤ n := by simpa using Fintype.card_le_of_embedding f.toEmbedding
  have := cap H
  omega

theorem compare (ab : a < b) :
    forcingNumber n k a < forcingNumber n k b ↔ k ≤ n ∧ a ≤ k.choose 2 := by
  constructor
  · intro lt
    constructor
    · by_contra! u
      rw [impossible (Or.inl u),impossible (Or.inl u)] at lt
      exact lt.false
    · by_contra! u
      rw [impossible (Or.inr u),impossible (Or.inr (u.trans ab))] at lt
      exact lt.false
  rintro ⟨kn,lo⟩
  rcases le_or_gt b (k.choose 2) with h|h
  · have := gap kn ab.le h
    omega
  rw [impossible (Or.inr h)]
  exact Nat.lt_succ_of_le (feasible kn lo)

theorem sharp (h : l ≤ k.choose 2) : forcingNumber k k l = l := by
  refine le_antisymm (forcing_le ?_) (floor_bound (by omega))
  exact fun H w => ⟨H,w,IsContained.of_le le_rfl⟩

lemma quarter (k : ℕ) : k^2 / 4 ≤ k.choose 2 := by
  rw [Nat.choose_two_right]
  rcases k with _|_|k
  · decide
  · decide
  rw [Nat.add_sub_cancel]
  have h : (k+1+1)^2 ≤ 2 * ((k+1+1)*(k+1)) := by nlinarith
  omega

theorem strict_finite (kn : k ≤ n) :
    StrictMonoOn (forcingNumber n k) (Set.Iic (k.choose 2 + 1)) := by
  intro a _ b hb ab
  apply (compare ab).mpr
  exact ⟨kn, Nat.le_of_lt_succ (ab.trans_le hb)⟩

theorem erdos_766.parts.ii (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, StrictMonoOn (forcingNumber n k) (Set.Ioc k (k^2 / 4)) := by
  filter_upwards [eventually_ge_atTop k] with n kn
  intro a ha b _ ab
  exact (compare ab).mpr ⟨kn,ha.2.trans (quarter k)⟩

#print axioms compare
#print axioms sharp
#print axioms strict_finite
#print axioms erdos_766.parts.ii
end Bounds766
