import ErdosGraph3.GapTraceCut
import ErdosGraph3.GapTraceHeavy

/-!
# An absolute upper bound for consecutive diagonal Ramsey numbers

Use the trace estimate in both colours and count the cross
pairs at each of the two resulting vertices. Above the
claimed bound the two large neighbourhoods would have too
many vertices in common.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

theorem diagonal_small (g : Avoid G S (m+1) (m+1)) :
    23 * (#S+1) < 576 * diag (m+1) := by
  by_contra! h
  have q := Nat.succ_pos m
  have w : 1 ≤ diag (m+1) := Nat.le_trans q (Spencer.trivial_size q)
  have u := wide (k := m+1) q (S := S) (by omega)
  obtain ⟨x,i,l⟩ := heavy g q u
  obtain ⟨y,j,r⟩ := heavy g.flip q u
  have a := minor g i h l
  have b := minor g.flip j h r
  rw [compl_compl] at b
  have c := complement G S x
  have d := complement Gᶜ S y
  rw [compl_compl] at d
  have e := ball_le G S x
  have f := ball_le Gᶜ S y
  have s : near G S x ∪ near Gᶜ S y ⊆ S :=
    union_subset (fun _ e => (mem_near.mp e).1) (fun _ e => (mem_near.mp e).1)
  have z := card_union_add_card_inter (near G S x) (near Gᶜ S y)
  have v := card_le_card s
  have t := mixed g i j
  omega

theorem diagonal_ratio (p : 1 ≤ k) : 23 * diag (k+1) < 576 * diag k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have u := positive (m+1) (m+1)
  obtain ⟨G,g⟩ := witness (Nat.sub_lt u (by decide : 0 < 1))
  have t := diagonal_small g
  rw [card_univ,Fintype.card_fin,Nat.sub_add_cancel u] at t
  exact t
#print axioms diagonal_small
#print axioms diagonal_ratio
end RamseyGaps.Trace
