import ErdosGraph3.GapLocalExistence
import ErdosGraph3.GapLocalRed
import ErdosGraph3.GapRamseySubset

/-!
# Spencer's finite criterion for diagonal Ramsey numbers

Apply the two-colour counting lemma to the clique
constraints. This is a local-lemma bound of Spencer type,
with the exact number of cliques containing an edge.
-/

noncomputable section
namespace RamseyGaps.Local
open Finset Real
open scoped Classical

variable {V : Type} {P Q E : Finset V} {S T : Finset (Finset V)}
  {m n k N b d : ℕ} {a z : ℝ}

theorem spencer (p : 3 ≤ k) (h : exp 1 * (k.choose 2:ℝ) * ((N-2).choose (k-2):ℝ)
    ≤ 2^(k.choose 2 - 1)) : N < diag k := by
  have q : 3 ≤ k.choose 2 := by
    exact (show 3 ≤ Nat.choose 3 2 by decide).trans (Nat.choose_le_choose 2 p)
  obtain ⟨b,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.choose 2 ≠ 0)
  rw [e,Nat.succ_sub_one,Nat.cast_succ] at h
  obtain ⟨z,a,u⟩ := allowance (by omega : 0 < b) h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let P : Finset (Fin N) := univ
  have j := system_of_cliques P e
  have c : #P = N := by simp [P]
  rw [c] at j
  obtain ⟨T,i⟩ := colour j a u (P.powersetCard 2)
  simpa only [card_univ,Fintype.card_fin,diag] using (avoids i).small
#print axioms spencer
end RamseyGaps.Local
