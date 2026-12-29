import ErdosGraph3.PiecesCover

/-!
# A Ramsey recurrence with a choice of piece at each step

Use i for the remaining number of red-neighbourhood restrictions.
The predicate room i S n specifies a sufficient host order n for
the target S. One can either use the full target in a neighbourhood,
or reserve enough sites to attach a piece after embedding the rest.
The choice may depend on the observed maximum red degree.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable {cost : Finset W → ℕ} {room : ℕ → Finset W → ℕ → Prop}

structure Recurrence (H : SimpleGraph W) (A : Finset W) (cost : Finset W → ℕ)
    (a j : ℕ) (room : ℕ → Finset W → ℕ → Prop) : Prop where
  base : ∀ S ⊆ A, ∀ n, room 0 S n → a*#S ≤ n
  positive : ∀ i < j, ∀ S ⊆ A, S.Nonempty → ∀ n, room (i+1) S n → 0 < n
  step : ∀ i < j, ∀ S ⊆ A, S.Nonempty → ∀ n, room (i+1) S n → ∀ d,
    room i S d ∨ ∃ B ⊆ S, B.Nonempty ∧ room (i+1) (S \ B) n ∧
      #(S \ B) + #(rim H S B)*d + cost B ≤ n

lemma Limited.fit_zero [Nonempty V] (l : Limited R Y a 0)
    (size : a*#S ≤ #Y) (ap : 0 < a) (H : SimpleGraph W) : Fits H R S Y := by
  have low : Degenerate H S (#S) := by
    intro T sub ne
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,(deg_lt H hx).le.trans (card_le_card sub)⟩
  apply greedy low (D := a-1) (fun v hv => by have := l.zero v hv; omega)
  rw [Nat.mul_sub, Nat.mul_one]
  have u : #S ≤ #S*a := Nat.le_mul_of_pos_right _ ap
  rw [mul_comm a] at size
  omega

lemma Recurrence.fit [Nonempty V] (p : Recurrence H A cost a j room) (ap : 0 < a)
    (sup : Supply H R A cost) (hi : i ≤ j) (l : Limited R Y a i)
    (s : S ⊆ A) (h : room i S (#Y)) : Fits H R S Y := by
  induction i generalizing S Y with
  | zero => exact l.fit_zero (p.base S s _ h) ap H
  | succ i ih =>
    induction S using Finset.strongInductionOn with
    | _ S prior =>
      rcases S.eq_empty_or_nonempty with rfl|ne
      · exact ⟨fun _ => Classical.arbitrary V,by simp⟩
      have nonempty := card_pos.mp (p.positive i hi S s ne _ h)
      obtain ⟨x,hx,red⟩ := exists_max_image Y (deg R Y) nonempty
      rcases p.step i hi S s ne _ h (deg R Y x) with descend|⟨B,b,q,r,t⟩
      · exact (ih (by omega) (l.down hx) s descend).mono near_subset
      have sub : S \ B ⊂ S := by
        refine ⟨sdiff_subset,fun c => ?_⟩
        obtain ⟨y,hy⟩ := q
        exact (mem_sdiff.mp (c (b hy))).2 hy
      exact attach_piece s b q sup (prior _ sub (sdiff_subset.trans s) r) red t

theorem Recurrence.arrow [Fintype U] [Fintype W] [Nonempty V]
    (p : Recurrence H univ cost a j room) (ap : 0 < a) (cv : Covers P C)
    (cc : #C = j+1) (out : #(univ \ C) ≤ a)
    (sup : ¬ P ⊑ R → Supply H R univ cost) (Y : Finset V)
    (h : room j univ (#Y)) : P ⊑ R ∨ H ⊑ Rᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  exact (p.fit ap (sup no) le_rfl (limited_of_cover cv cc out no Y)
    Subset.rfl h).copy

#print axioms Limited.fit_zero
#print axioms Recurrence.fit
#print axioms Recurrence.arrow
end Bounds568
