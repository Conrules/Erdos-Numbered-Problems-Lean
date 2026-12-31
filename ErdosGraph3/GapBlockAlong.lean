import ErdosGraph3.GapBlockApart

/-!
# Increasing both clique targets

Apply the disjoint union construction twice, reversing
colours between applications. This gives a lower bound on
every d-step difference in terms of R(d+1,k).
-/

noncomputable section
namespace RamseyGaps.Blocks
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {k l m n s t d : ℕ} {x y : ℝ}

lemma swap_le (m n : ℕ) : R (m+1) (n+1) ≤ R (n+1) (m+1) :=
  Forces.upper fun G g => universal n m Gᶜ g.flip

theorem swap (m n : ℕ) : R (m+1) (n+1) = R (n+1) (m+1) :=
  Nat.le_antisymm (swap_le _ _) (swap_le _ _)

lemma enlarge (e : k ≤ l) : R (k+1) (n+1) ≤ R (l+1) (n+1) := by
  apply Forces.upper
  intro G g
  exact universal l n G ⟨fun _ i c => (g.1 i c).trans e,g.2⟩

theorem join (k m n : ℕ) :
    R (k+1) (m+1) + R (k+1) (n+1) ≤ R (k+1) (m+n+1) + 1 := by
  have p := positive k m
  have q := positive k n
  obtain ⟨G,g⟩ := witness (Nat.sub_lt p (by decide : 0 < 1))
  obtain ⟨H,h⟩ := witness (Nat.sub_lt q (by decide : 0 < 1))
  have t := (apart_avoid g h).small
  rw [card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at t
  omega

theorem along (k d : ℕ) :
    diag (k+1) + 2*R (d+1) (k+1) ≤ diag (k+1+d) + 2 := by
  have a := join k k d
  rw [swap k (k+d)] at a
  have b := join (k+d) k d
  have c := enlarge (n := d) (Nat.le_add_right k d)
  unfold diag
  rw [swap d k,show k+1+d = k+d+1 by omega]
  omega
#print axioms swap
#print axioms enlarge
#print axioms join
#print axioms along
end RamseyGaps.Blocks
