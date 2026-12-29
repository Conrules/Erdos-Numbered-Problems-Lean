import ErdosGraph3.PiecesAssembly

/-!
# Variable piece sizes and variable boundaries

An order is specified inductively by its last piece and the
order before that piece. No connectedness or induced-copy
condition is required on a piece. The second criterion only
uses the number of earlier vertices that touch the piece.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

inductive Order (ok : Finset W → Finset W → Prop) : Finset W → Prop
  | empty : Order ok ∅
  | last {S B : Finset W} (part : B ⊆ S) (ne : B.Nonempty) (legal : ok S B)
      (before : Order ok (S \ B)) : Order ok S

variable {ok : Finset W → Finset W → Prop} {cost g : Finset W → ℕ}

lemma Order.peel (A : Finset W)
    (p : ∀ S ⊆ A, S.Nonempty → ∃ B ⊆ S, B.Nonempty ∧ ok S B) :
    Order ok A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · exact .empty
    obtain ⟨B,b,t,v⟩ := p _ Subset.rfl ne
    refine .last b t v (ih _ ?_ (fun _ sub => p _ (sub.trans sdiff_subset)))
    obtain ⟨x,hx⟩ := t
    exact ⟨sdiff_subset,fun e => (mem_sdiff.mp (e (b hx))).2 hx⟩

lemma Order.assembly (p : Order ok A) (mono : Monotone g)
    (admissible : ∀ S ⊆ A, ∀ B ⊆ S, B.Nonempty → ok S B →
      a*#S ≤ g S ∧ #(S \ B)+cost B ≤ g S ∧ (#(rim H S B)+1)^j*g S ≤ m) :
    Assembly H cost a j m A (g A) := by
  induction p with
  | empty => exact .nil _
  | @last S B b ne h _ ih =>
    obtain ⟨size,piece,cut⟩ := admissible S Subset.rfl _ b ne h
    exact .step b ne (ih (fun T sub => admissible T (sub.trans sdiff_subset)))
      (mono sdiff_subset) size piece cut

def Blocks (H : SimpleGraph W) (m k : ℕ) (A : Finset W) :=
  Order (fun S B => (#B)^2 ≤ m ∧ #(rim H S B) ≤ k) A

lemma Blocks.assembly (p : Blocks H m k A) (ap : 0 < a) (c j : ℕ) :
    Assembly H (fun B => c*(#B)^2) a j
      ((k+1)^j*(a*#A + c*m)) A (a*#A + c*m) := by
  let g := fun _ : Finset W => a*#A + c*m
  apply Order.assembly (g := g) p (fun _ _ _ => le_rfl)
  rintro S sub B _ _ ⟨small,width⟩
  have l := card_le_card sub
  have h : #(S \ B) ≤ a*#A := (card_le_card sdiff_subset).trans
    (l.trans (Nat.le_mul_of_pos_left _ ap))
  exact ⟨by unfold g; have := Nat.mul_le_mul_left a l; omega,
    by unfold g; have := Nat.mul_le_mul_left c small; omega,
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)⟩

#print axioms Order.peel
#print axioms Order.assembly
#print axioms Blocks.assembly
end Bounds568
