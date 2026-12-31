import ErdosGraph3.SkewInverseMass

/-!
# The inverse diagonal Ramsey threshold

The shift by one records the largest allowed clique size in each colour.
-/

noncomputable section
namespace Bounds563.Inverse
open Finset SimpleGraph Real Filter RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S X Y : Finset V} {x y : V}
  {n m k l j : ℕ} {α β r c : ℝ}

lemma exists_iff : F n α ≤ m ↔ ∃ G : SimpleGraph (Fin n), balanced G m α := by
  constructor
  · intro h
    obtain ⟨G,g⟩ := attained n α
    exact ⟨G,fun S i => g S (h.trans i)⟩
  exact fun h => Nat.sInf_le (s := {l | ∃ G : SimpleGraph (Fin n), balanced G l α}) h

lemma positive_F (n : ℕ) (α : ℝ) : 0 < F n α := by
  by_contra! h
  obtain ⟨G,g⟩ := exists_iff.mp h
  have r := (g ∅ (by simp)).1
  simp [mass,arcs] at r

theorem dual_zero (n m : ℕ) :
    F n 0 ≤ m+1 ↔ n < RamseyGaps.diag (m+1) := by
  rw [exists_iff]
  simp only [zero_iff]
  constructor
  · rintro ⟨G,g⟩
    simpa only [card_univ,Fintype.card_fin,RamseyGaps.diag] using g.small
  exact fun h => witness h

lemma monotone_density (n : ℕ) (l : α ≤ β) : F n α ≤ F n β := by
  obtain ⟨G,h⟩ := attained n β
  apply exists_iff.mpr
  refine ⟨G,fun S i => ?_⟩
  have v : 1 ≤ (#S:ℝ) := by exact_mod_cast (positive_F n β).trans_le i
  have s := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l
    (Nat.cast_nonneg (α := ℝ) #S)) (sub_nonneg.mpr v)
  exact ⟨s.trans_lt (h S i).1,s.trans_lt (h S i).2⟩
#print axioms positive_F
#print axioms dual_zero
#print axioms monotone_density
end Bounds563.Inverse
