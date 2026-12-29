import ErdosGraph3.PiecesBound

/-!
# An adaptive boundary test for Erdős 568

At a prefix of size s allow a piece of squared order at most
f(s). Its boundary width b may grow with decreasing s so long
as (1+b)ʲ(s+f(s)) ≤ M. Here j+1 counts cover vertices of P.
The function f can be any nondecreasing natural-valued function.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable [Fintype U] [Fintype V] [Fintype W]

def allowed (H : SimpleGraph W) (f : ℕ → ℕ) (j m : ℕ)
    (S B : Finset W) : Prop :=
  (#B)^2 ≤ f (#S) ∧ (#(rim H S B)+1)^j*(#S+f (#S)) ≤ m

variable {f : ℕ → ℕ}

omit [Fintype W] in
lemma adaptive_build (mono : Monotone f) (h : Order (allowed H f j m) A)
    (ap : 0 < a) (c : ℕ) :
    Assembly H (fun B => c*(#B)^2) a j (max a c * m) A
      (max a c * (#A+f (#A))) := by
  let g (S : Finset W) := max a c * (#S+f (#S))
  have inc : Monotone g := by
    intro S T h
    have u := card_le_card h
    exact Nat.mul_le_mul_left _ (Nat.add_le_add u (mono u))
  apply h.assembly inc
  rintro S _ B _ _ ⟨b,w⟩
  have l : #(S \ B) ≤ max a c * #S := (card_le_card sdiff_subset).trans
    (Nat.le_mul_of_pos_left _ (ap.trans_le (le_max_left _ _)))
  refine ⟨Nat.mul_le_mul (le_max_left _ _) (Nat.le_add_right _ _),?_,?_⟩
  · unfold g
    rw [Nat.mul_add]
    exact Nat.add_le_add l (Nat.mul_le_mul (le_max_right _ _) b)
  unfold g
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ w

theorem erdos_568_profile (P : SimpleGraph U) (H : SimpleGraph W)
    (cv : Covers P C) (cc : #C = j+1) (ap : 0 < a) (out : #(univ \ C) ≤ a)
    (q : Quadratic P c) (mono : Monotone f) (plan : Order (allowed H f j m) univ)
    (size : max a c * m ≤ Fintype.card V) (mp : 0 < m)
    (R : SimpleGraph V) : P ⊑ R ∨ H ⊑ Rᶜ := by
  have pos := Nat.mul_pos (ap.trans_le (le_max_left a c)) mp
  let _ := Fintype.card_pos_iff.mp (pos.trans_le size)
  have r := adaptive_build mono plan ap c
  apply or_iff_not_imp_left.mpr
  intro no
  have ord : max a c * (#(univ : Finset W)+f (#(univ : Finset W))) ≤ max a c * m ∨
      (univ : Finset W) = ∅ := by
    generalize (univ : Finset W) = S at plan ⊢
    cases plan with
    | empty => exact Or.inr rfl
    | last _ _ h _ =>
      exact Or.inl (Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by positivity)).trans h.2))
  rcases ord with v|e
  · exact (r.fit ap (q.supply no _ _) (limited_of_cover cv cc out no univ)
      (by simpa only [card_univ]) v).copy
  apply Fits.copy (B := (univ : Finset V))
  rw [e]
  exact ⟨fun _ => Classical.arbitrary V,by simp⟩

theorem erdos_568_obstruction (P : SimpleGraph U) (H : SimpleGraph W)
    (cv : Covers P C) (cc : #C = j+1) (ap : 0 < a) (out : #(univ \ C) ≤ a)
    (q : Quadratic P c) (mono : Monotone f) (size : max a c * m ≤ Fintype.card V)
    (mp : 0 < m) (no : ¬ P ⊑ R) (miss : ¬ H ⊑ Rᶜ) :
    ∃ S : Finset W, S.Nonempty ∧ ∀ B ⊆ S, B.Nonempty → (#B)^2 ≤ f (#S) →
      m < (#(rim H S B)+1)^j*(#S+f (#S)) := by
  by_contra! v
  apply miss
  have h : Order (allowed H f j m) univ := by
    apply Order.peel
    intro S _ s
    obtain ⟨B,b,t,k,w⟩ := v S s
    exact ⟨B,b,t,k,w⟩
  exact (erdos_568_profile P H cv cc ap out q mono h size mp R).resolve_left no

#print axioms adaptive_build
#print axioms erdos_568_profile
#print axioms erdos_568_obstruction
end Bounds568
