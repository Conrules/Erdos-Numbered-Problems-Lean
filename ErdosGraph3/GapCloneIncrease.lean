import ErdosGraph3.GapCloneRoot

/-!
# The one-step increment and a diagonal corollary

This is the special case of Corollary 3 of Xu, Shao
and Radziszowski (2011) with one input target two.
For fixed k at least five the increment is at least
2k−2. Changing both targets yields a linear bound in
the direction of Erdős 812(ii).
-/

noncomputable section
namespace RamseyGaps.Clone
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k m n a b : ℕ}
  {z : Fin k ↪ V} {A : Finset V} {X Y : Finset (Fin k)}

theorem increase (p : 4 ≤ k) (l : 0 < m) :
    R (k+1) (m+1) + 2*k ≤ R (k+1) (m+2) := by
  have w := positive k m
  obtain ⟨G,g⟩ := witness (Nat.sub_lt w (by decide : 0 < 1))
  obtain ⟨z,v⟩ := root l (by omega : 0 < k) g
  have u := (expand_safe p v g).small
  simp only [Host,card_univ,Fintype.card_sum,Fintype.card_fin] at u
  change R (k+1) (m+1) - 1 + k + k < R (k+1) (m+2) at u
  omega

theorem step (p : 5 ≤ k) (l : 2 ≤ m) : R k m + (2*k-2) ≤ R k (m+1) := by
  obtain ⟨x,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨y,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [h,e,show 2*(x+1)-2=2*x by omega]
  exact increase (by omega) (by omega)

theorem diagonal (p : 5 ≤ k) : RamseyGaps.diag k + (4*k-2) ≤ RamseyGaps.diag (k+1) := by
  have a := step p (by omega : 2 ≤ k)
  have b := step (by omega : 5 ≤ k+1) (by omega : 2 ≤ k)
  have h : R (k+1) k = R k (k+1) := by
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact Blocks.swap (x+1) x
  rw [h] at b
  unfold RamseyGaps.diag
  omega

#print axioms increase
#print axioms step
#print axioms diagonal
end RamseyGaps.Clone
