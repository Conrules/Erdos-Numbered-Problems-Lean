import ErdosGraph3.DegenerateBudget
import ErdosGraph3.ColexCommon

/-!
# Sparse patterns at the diagonal Ramsey threshold

A condition involving only the order and the degeneracy
suffices for comparison with the proposed extremizer.
The size of the host is the exact diagonal threshold.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


open Bounds87
variable [Fintype V]

lemma limited (h : G.Free C) (l : Fintype.card V ≤ m) (S : Finset W) :
    Limited C S m := by
  intro T _ c
  by_contra! b
  exact h (copy_in_clique G c (l.trans b.le))

theorem small_order (g : Degenerate G univ d) (p : 128 ≤ n)
    (z : Fintype.card V < 2^s) (h : 2*cost s s d ≤ n) :
    diagonalGraphRamsey G ≤ RamseyGaps.diag n := by
  apply hit_upper
  intro C
  by_cases l : G ⊑ Cᶜ
  · exact Or.inr l
  have u := pay p (show Fintype.card V + 1 ≤ 2^s from z) h
  exact Or.inl (force g (by simp : #(univ : Finset V) ≤ Fintype.card V)
    (limited (G := G) (C := Cᶜ) l le_rfl univ) z (by simpa using
      (Nat.le_of_add_right_le u))).copy

theorem sparse_order (g : Degenerate G univ d) (p : 128 ≤ n)
    (h : let s := Nat.log 2 (Fintype.card V)+1
         2+2*(s+1)*s+s*(s+3)*d ≤ n) :
    diagonalGraphRamsey G ≤ RamseyGaps.diag n :=
  small_order g p (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    (by rw [cost_exact]; exact h)

#print axioms limited
#print axioms small_order
#print axioms sparse_order
end Bounds545.Sparse
