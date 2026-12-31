import ErdosGraph3.SkewInverseEndpoint

/-!
# The Ramsey threshold with a density parameter

The first order at which no graph passes the test at m is the
strict inverse of F. This definition includes m = 0.
-/

noncomputable section
namespace Bounds563.Inverse
open Finset SimpleGraph Real Filter RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S X Y : Finset V} {x y : V}
  {n m k l j : ℕ} {α β r c : ℝ}

lemma pull_mass (G : SimpleGraph V) (f : W ↪ V) (S : Finset W) :
    mass (G.comap f) S = mass G (S.map f) := by
  simp only [mass,arcs_sum,sum_map,SimpleGraph.comap_adj]

lemma pull (f : W ↪ V) (h : balanced G m α) : balanced (G.comap f) m α := by
  rw [balanced_iff] at h ⊢
  intro S i
  rw [pull_mass]
  simpa only [card_map] using h (S.map f) (by simpa only [card_map])

lemma monotone_order (α : ℝ) : Monotone fun n => F n α := by
  intro l n h
  obtain ⟨G,g⟩ := attained n α
  exact exists_iff.mpr ⟨_,pull (Fin.castLEEmb h) g⟩

def threshold (α : ℝ) (m : ℕ) : ℕ := sInf {n | m < F n α}

lemma reaches (h : 0 ≤ α) (m : ℕ) : m < F (threshold α m) α := by
  have v : ∃ n, m < F n α := by
    cases m with
    | zero => exact ⟨0,positive_F 0 α⟩
    | succ m =>
      refine ⟨RamseyGaps.diag (m+1),?_⟩
      apply lt_of_not_ge
      intro i
      exact (Nat.lt_irrefl _) ((dual_zero _ m).mp ((monotone_density _ h).trans i))
  exact Nat.sInf_mem (s := {n | m < F n α}) v

theorem inverse (h : 0 ≤ α) (m n : ℕ) : F n α ≤ m ↔ n < threshold α m := by
  constructor
  · intro g
    by_contra! j
    exact (reaches h m).not_ge ((monotone_order α j).trans g)
  intro g
  by_contra! j
  exact g.not_ge (Nat.sInf_le (s := {n | m < F n α}) j)
#print axioms pull_mass
#print axioms monotone_order
#print axioms reaches
#print axioms inverse
end Bounds563.Inverse
