import ErdosGraph3.ConfigVolumeCriterion

/-!
# Exact dense threshold for every number of edges

The first v for which the balanced product reaches s is
the threshold for o(n^r). It is finite and at most rs.
-/

noncomputable section
namespace Bounds1157.Volume
open Finset Filter Bounds1158 Bounds1157.Sample
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {ι : Fin r × Fin q ↪ V} {D : Fin r → Finset (Fin q)} {U : Finset V}

open scoped ENat

lemma multiple (p : 0 < r) (a : ℕ) : volume r (r*a) = a^r := by
  simp [volume,Nat.mul_div_cancel_left _ p]

lemma exists_size (p : 0 < r) (q : 0 < s) : ∃ v : ℕ, s ≤ volume r v := by
  exact ⟨r*s,by rw [multiple p]; exact le_self_pow₀ q p.ne'⟩

theorem compare_threshold (p : 2 ≤ r) (q : 0 < s) :
    threshold r r s ≤ (v : ℕ∞) ↔ s ≤ volume r v :=
  (Links.threshold_iff q).trans (criterion p)

theorem exact_threshold (p : 2 ≤ r) (q : 0 < s) :
    threshold r r s = (Nat.find (exists_size (by omega : 0 < r) q) : ℕ∞) := by
  let z := exists_size (by omega : 0 < r) q
  apply le_antisymm
  · exact (compare_threshold p q).mpr (Nat.find_spec z)
  · refine le_iInf fun v => le_iInf fun h => ?_
    exact_mod_cast Nat.find_min' z ((criterion p).mp h)

theorem bracket (p : 2 ≤ r) (a : volume r v < s) (b : s ≤ volume r (v+1)) :
    threshold r r s = (↑(v+1:ℕ) : ℕ∞) := by
  refine le_antisymm ((compare_threshold p (by omega : 0 < s)).mpr b)
    (le_iInf (fun k => le_iInf (fun h => ?_)))
  have w := (criterion p).mp h
  have j : v < k := by
    by_contra! i
    exact a.not_ge (w.trans (monotone (by omega) i))
  exact_mod_cast (show v+1 ≤ k from j)

#print axioms multiple
#print axioms exists_size
#print axioms compare_threshold
#print axioms exact_threshold
#print axioms bracket
end Bounds1157.Volume
