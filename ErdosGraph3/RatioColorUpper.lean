import ErdosGraph3.RatioColorGreedy

/-!
# A finite comparison for Erdős 627

The upper bound is the sum of the reciprocals of the minimum
products up to order n. The cutoff estimate works for any m > 0.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

theorem upper (h : 0 < n) : maxChromaticCliqueRatio n ≤ budget n := by
  apply ciSup_le
  intro G
  obtain ⟨c,j,v⟩ := greedy G univ
  rw [card_univ,Fintype.card_fin] at v
  have t : G.chromaticNumber.toNat ≤ c :=
    ENat.toNat_le_of_le_natCast (paint_all j).chromaticNumber_le
  rw [div_le_iff₀' (Nat.cast_pos.mpr (num_pos G h))]
  exact (Nat.cast_le.mpr t).trans v

theorem envelope (h : 0 < n) :
    (n:ℝ)/p n ≤ maxChromaticCliqueRatio n ∧
    maxChromaticCliqueRatio n ≤ ∑ i ∈ range n, 1 / (p (i+1):ℝ) :=
  ⟨lower h,upper h⟩

theorem cutoff (h : 0 < n) (i : 0 < m) :
    maxChromaticCliqueRatio n ≤ m + (n:ℝ)/p m := (upper h).trans (split n i)
#print axioms upper
#print axioms envelope
#print axioms cutoff
end Bounds627
