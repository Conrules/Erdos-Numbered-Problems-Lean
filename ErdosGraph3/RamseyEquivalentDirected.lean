import ErdosGraph3.RamseyEquivalentFour

/-!
# Directed caterpillars on a triple input

A tree without a right fork on three leaves always peels off a
right singleton. The opposite direction is symmetric. Keep track
of two directed minors sharing the bottom two leaves of a comb.
-/

noncomputable section
namespace Bounds562.Step.Spine
open Finset Bounds86 Bounds564.Cube Shape Barrier
open scoped Classical

variable {n k m r i j : ℕ} {S : Finset (Word n)} {p q t u : Shape}
  {c : Finset (Fin n) → Bool} {b : Bool}

lemma forth_size (i : ℕ) : mass (forth i) = i+1 ∧ span (forth i) = i+1 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    rw [forth,mass,span,mass,span,ih.1,ih.2]
    omega

lemma forth_comb (i : ℕ) : Comb (forth i) :=
  (forth_size i).2.trans (forth_size i).1.symm

lemma forth_minor (v : Minor u (forth i)) : ∃ j ≤ i, u = forth j := by
  induction i generalizing u with
  | zero =>
    have h := v.le
    rw [(forth_size 0).1] at h
    exact ⟨0,le_rfl,single.mp (by have := positive u; omega)⟩
  | succ i ih =>
    rw [forth] at v
    rcases divide v rfl with a|a|⟨x,y,g,h,rfl⟩
    · have := a.le
      rw [mass] at this
      exact ⟨0,by omega,single.mp (by have := positive u; omega)⟩
    · obtain ⟨j,l,rfl⟩ := ih a
      exact ⟨j,by omega,rfl⟩
    obtain ⟨j,l,rfl⟩ := ih h
    have := g.le
    rw [mass] at this
    have o := single.mp (show mass x = 1 by have := positive x; omega)
    exact ⟨j+1,by omega,by simp only [o,forth]⟩

lemma pair (h : t ≠ tip) : Minor (back 1) t := by
  cases t with
  | tip => contradiction
  | join p q => exact .both (Step.singleton p) (Step.singleton q)

theorem no_right (h : ¬Minor (forth 2) t) : ∃ i, t = back i := by
  induction t with
  | tip => exact ⟨0,rfl⟩
  | join p q u _ =>
    have e : q = tip := by
      by_contra a
      exact h (.both (Step.singleton p) (pair a))
    obtain ⟨i,rfl⟩ := u fun x => h (.left x)
    exact ⟨i+1,by rw [e,back]⟩

theorem no_left (h : ¬Minor (back 2) t) : ∃ i, t = forth i := by
  induction t with
  | tip => exact ⟨0,rfl⟩
  | join p q _ u =>
    have e : p = tip := by
      by_contra a
      exact h (.both (pair a) (Step.singleton q))
    obtain ⟨i,rfl⟩ := u fun x => h (.right x)
    exact ⟨i+1,by rw [e,forth]⟩

theorem cover (h : Comb t) (z : t ≠ tip) :
    ∃ i j, Minor (back i) t ∧ Minor (forth j) t ∧ i+j = mass t := by
  induction t with
  | tip => contradiction
  | join p q v w =>
    rcases comb.mp h with ⟨rfl,a⟩|⟨rfl,a⟩
    · by_cases b : q = tip
      · subst q
        exact ⟨1,1,.refl _,.refl _,rfl⟩
      obtain ⟨i,j,l,r,e⟩ := w a b
      exact ⟨i,j+1,.right l,.both (.refl _) r,by rw [mass,mass]; omega⟩
    by_cases b : p = tip
    · subst p
      exact ⟨1,1,.refl _,.refl _,rfl⟩
    obtain ⟨i,j,l,r,e⟩ := v a b
    exact ⟨i+1,j,.both l (.refl _),.left r,by rw [mass,mass]; omega⟩

#print axioms no_right
#print axioms no_left
#print axioms cover
end Bounds562.Step.Spine
