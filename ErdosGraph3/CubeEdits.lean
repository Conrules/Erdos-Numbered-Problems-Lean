import ErdosGraph3.CubeCounting
import ErdosGraph3.CubeStability

/-!
# Counting edge edits without orientation multiplicities

Two cube subgraphs disagree in a direction with probability equal
to the fraction of edges in that direction in the symmetric
difference. Use the degree sum of the difference graph so that
each changed undirected edge is counted at its two endpoints.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {n : ℕ} {H K : Graph n}

def changes (H K : Graph n) := (H \ K) ⊔ (K \ H)

def edits (H K : Graph n) :=
  ((H.edgeSet \ K.edgeSet) ∪ (K.edgeSet \ H.edgeSet)).ncard

theorem changes_cube (h : H ≤ cube n) (k : K ≤ cube n) : changes H K ≤ cube n := by
  intro u v e
  rw [changes,sup_adj,sdiff_adj,sdiff_adj] at e
  exact e.elim (fun a => h a.1) (fun b => k b.1)

theorem changes_one (H K : Graph n) (i : Fin n) (x : Finset (Fin n)) :
    edgeRule H i x ≠ edgeRule K i x ↔ edgeRule (changes H K) i x = 1 := by
  rw [edge_iff,changes,sup_adj,sdiff_adj,sdiff_adj]
  unfold edgeRule
  split_ifs <;> simp [*]

theorem edit_degree (h : H ≤ cube n) (k : K ≤ cube n) (x : Finset (Fin n)) :
    ∑ i, ind (edgeRule H i x ≠ edgeRule K i x) = ((changes H K).degree (vec n x) : ℝ) := by
  have e (i : Fin n) : ind (edgeRule H i x ≠ edgeRule K i x) =
      if edgeRule (changes H K) i x = 1 then (1 : ℝ) else 0 := by
    rw [ind]
    simp only [changes_one H K]
  simp only [e,← sum_filter,sum_const,nsmul_eq_mul,mul_one,direction_card (changes_cube h k)]

theorem edit_identity (h : H ≤ cube n) (k : K ≤ cube n) :
    (2 : ℝ)^n * (∑ i, err (edgeRule H) (edgeRule K) i) = 2 * edits H K := by
  unfold err
  rw [← mean_sum univ (fun i x => ind (edgeRule H i x ≠ edgeRule K i x)),scale_mean]
  simp only [edit_degree h k]
  rw [degree_sum,changes,edgeSet_sup,edgeSet_sdiff,edgeSet_sdiff,edits]

theorem edits_zero (H : Graph n) : edits H H = 0 := by simp [edits]

#print axioms changes_one
#print axioms edit_identity
end Bounds86
