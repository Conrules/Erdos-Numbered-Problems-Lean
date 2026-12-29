import ErdosGraph3.PiecesInterpolation

/-!
# A Ramsey bound for an ordered sequence of pieces

Peel one nonempty piece B at a time. Its price is an upper
bound for the Ramsey number against H[B]. The budget x must
cover that price plus all earlier vertices and also a times
the current order. It can increase as pieces are attached.
Only sets actually encountered in this order need to be tested.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable {cost : Finset W → ℕ} {x y : ℕ}

inductive Assembly (H : SimpleGraph W) (cost : Finset W → ℕ)
    (a j m : ℕ) : Finset W → ℕ → Prop
  | nil (x : ℕ) : Assembly H cost a j m ∅ x
  | step {S B : Finset W} {x y : ℕ} (b : B ⊆ S) (ne : B.Nonempty)
      (earlier : Assembly H cost a j m (S \ B) y) (inc : y ≤ x)
      (size : a*#S ≤ x) (piece : #(S \ B) + cost B ≤ x)
      (cut : (#(rim H S B)+1)^j*x ≤ m) : Assembly H cost a j m S x

lemma Assembly.capacity (h : Assembly H cost a j m S x) : a*#S ≤ x := by
  cases h with
  | nil => simp
  | step _ _ _ _ t => exact t

def available (H : SimpleGraph W) (cost : Finset W → ℕ) (a j m i : ℕ)
    (S : Finset W) (n : ℕ) :=
  ∃ x, Assembly H cost a j m S x ∧ enough m x j i n

lemma interpolation (H : SimpleGraph W) (A : Finset W) (cost : Finset W → ℕ)
    (ap : 0 < a) (jp : 0 < j) (m : ℕ) :
    Recurrence H A cost a j (available H cost a j m) := by
  constructor
  · rintro S _ n ⟨x,b,h⟩
    exact b.capacity.trans (h.first jp)
  · rintro i hi S _ ne n ⟨x,b,h⟩
    have xp := (Nat.mul_pos ap (card_pos.mpr ne)).trans_le b.capacity
    cases b with
    | nil => exact (not_nonempty_empty ne).elim
    | step _ _ _ _ _ _ cut =>
      exact (Nat.mul_pos (Nat.succ_pos _) xp).trans_le (h.buffer hi cut)
  rintro i hi S _ ne n ⟨x,b,h⟩ d
  by_cases w : enough m x j i d
  · exact Or.inl ⟨x,b,w⟩
  cases b with
  | nil => exact (not_nonempty_empty ne).elim
  | @step S B x y sub v p inc _ price cut =>
    exact Or.inr ⟨B,sub,v,⟨y,p,h.smaller inc⟩,by linarith only [price,h.pay hi cut w]⟩

theorem Assembly.fit [Nonempty V] (b : Assembly H cost a j m S x)
    (ap : 0 < a) (sup : Supply H R S cost) (l : Limited R Y a j) (sz : m ≤ #Y)
    (order : x ≤ m) : Fits H R S Y := by
  rcases Nat.eq_zero_or_pos j with rfl|jp
  · exact l.fit_zero (b.capacity.trans (order.trans sz)) ap H
  exact (interpolation H S cost ap jp m).fit ap sup le_rfl l Subset.rfl
    ⟨x,b,enough.last j x sz⟩

theorem Assembly.ramsey [Fintype U] [Fintype W] [Fintype V]
    (b : Assembly H cost a j m univ x) (ap : 0 < a) (cv : Covers P C)
    (cc : #C = j+1) (out : #(univ \ C) ≤ a)
    (sup : ¬ P ⊑ R → Supply H R univ cost) (ord : x ≤ m)
    (pos : 0 < m) (sz : m ≤ Fintype.card V) : P ⊑ R ∨ H ⊑ Rᶜ := by
  let _ := Fintype.card_pos_iff.mp (pos.trans_le sz)
  apply or_iff_not_imp_left.mpr
  intro no
  exact (b.fit ap (sup no) (limited_of_cover cv cc out no univ)
    (by simpa only [card_univ]) ord).copy

#print axioms Assembly.capacity
#print axioms interpolation
#print axioms Assembly.fit
#print axioms Assembly.ramsey
end Bounds568
