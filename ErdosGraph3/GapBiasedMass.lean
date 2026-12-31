import ErdosGraph3.GapBiasedBase

/-!
# Weighted counts for biased colourings

Give red variables weight one and blue variables weight w.
The mass of a family of colourings is subadditive on
unions, so overlapping encodings may be counted together.
-/

noncomputable section
namespace RamseyGaps.Biased
open Finset Real RamseyGaps.Local
open scoped Classical

variable {V : Type} {F H C D : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b c d r s : ℕ} {a w z : ℝ}

def wt (w : ℝ) (S T : Finset V) := w^(#S-#T)

def mass (w : ℝ) (S : Finset V) (C : Finset (Finset V)) :=
  ∑ T ∈ C, wt w S T

def value (F H : Finset (Finset V)) (w : ℝ) (S : Finset V) :=
  mass w S (valid F H S)

lemma nn (a : 0 ≤ w) (S T : Finset V) : 0 ≤ wt w S T := pow_nonneg a _

lemma mass_nn (a : 0 ≤ w) (S : Finset V) (C : Finset (Finset V)) : 0 ≤ mass w S C :=
  sum_nonneg fun _ _ => nn a _ _

lemma mono (a : 0 ≤ w) (S : Finset V) (h : C ⊆ D) :
    mass w S C ≤ mass w S D :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => nn a _ _

lemma join (a : 0 ≤ w) (S : Finset V) (C D : Finset (Finset V)) :
    mass w S (C ∪ D) ≤ mass w S C + mass w S D := by
  have t : mass w S (C ∪ D) + mass w S (C ∩ D) = mass w S C + mass w S D :=
    sum_union_inter
  have g := mass_nn a S (C ∩ D)
  linarith only [t,g]

lemma cover (a : 0 ≤ w) (S : Finset V) (C : Finset (Finset V))
    (f : Finset V → Finset (Finset V)) :
    mass w S (C.biUnion f) ≤ ∑ B ∈ C, mass w S (f B) := by
  induction C using Finset.induction_on with
  | empty => simp [mass]
  | @insert B C i ih =>
    rw [biUnion_insert,sum_insert i]
    exact (join a S _ _).trans (add_le_add le_rfl ih)
#print axioms join
#print axioms cover
end RamseyGaps.Biased
