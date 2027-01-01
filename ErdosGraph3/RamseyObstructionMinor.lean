import ErdosGraph3.RamseyOrbitSharp

/-!
# Inverting a minor operation on an ordered split tree

Each minor either lies entirely in one branch or has its own
top split induced by the two branches. A separate argument
shows that a subset of a configuration induces a minor.
-/

noncomputable section
namespace Bounds562.Step.Barrier
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}
  {a z b : Bool} {f : Shape → Bool}

variable {d e h L : ℕ} {F : Shape → Option Bool}
  {c : Finset (Fin n) → Bool}

lemma divide (v : Minor u t) (w : t = join p q) :
    Minor u p ∨ Minor u q ∨
      ∃ x y, Minor x p ∧ Minor y q ∧ u = join x y := by
  induction v generalizing p q with
  | refl => exact .inr (.inr ⟨p,q,.refl _,.refl _,w⟩)
  | left v _ => cases w; exact .inl v
  | right v _ => cases w; exact .inr (.inl v)
  | both i j _ _ => cases w; exact .inr (.inr ⟨_,_,i,j,rfl⟩)
  | trans s _ i j =>
    rcases j w with x|x|⟨a,b,l,r,d⟩
    · exact .inl (.trans s x)
    · exact .inr (.inl (.trans s x))
    rcases i d with x|x|⟨c,e,f,g,u⟩
    · exact .inl (.trans x l)
    · exact .inr (.inl (.trans x r))
    exact .inr (.inr ⟨c,e,.trans f l,.trans g r,u⟩)

theorem subset_minor {S T : Finset (Word n)} (g : Form S t)
    (j : T ⊆ S) (a : T.Nonempty) : Minor (model T) t := by
  induction t generalizing S T with
  | tip =>
    have x := card_le_card j
    have := card_pos.mpr a
    rw [Form] at g
    rw [show model T = tip from Form.model_eq (by rw [Form]; omega)]
    exact .refl _
  | join p q l r =>
    rw [Form] at g
    obtain ⟨i,L,R,w,rfl,b,d⟩ := g
    have e : T = T ∩ L ∪ T ∩ R := by rw [←inter_union_distrib_left,inter_eq_left.mpr j]
    by_cases v : (T ∩ L).Nonempty
    · by_cases z : (T ∩ R).Nonempty
      · obtain ⟨x,f⟩ := formed v
        obtain ⟨y,h⟩ := formed z
        have y₁ := l b inter_subset_right v
        have y₂ := r d inter_subset_right z
        rw [f.model_eq] at y₁
        rw [h.model_eq] at y₂
        have u := Form.joined (w.restrict inter_subset_right inter_subset_right v z) f h
        rw [e,u.model_eq]
        exact .both y₁ y₂
      rw [not_nonempty_iff_eq_empty.mp z,union_empty] at e
      exact .left (l b (inter_eq_left.mp e.symm) a)
    rw [not_nonempty_iff_eq_empty.mp v,empty_union] at e
    exact .right (r d (inter_eq_left.mp e.symm) a)

#print axioms divide
#print axioms subset_minor
end Bounds562.Step.Barrier
