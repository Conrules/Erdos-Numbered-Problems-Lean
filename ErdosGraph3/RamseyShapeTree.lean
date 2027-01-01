import ErdosGraph3.TreeTripleBit

/-!
# Ordered binary split trees for the stepping-up problem in Erdős 562

We use the caterpillar formulation of stepping up, as in Jartoux,
Keller, Smorodinsky and Yuditsky and in Lysenstøen, arXiv:2612.00040.
The span is the largest number of leaves in a caterpillar. The
relation Minor permits discarding leaves and suppressing unary nodes.
The left and right sides retain their order.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

inductive Shape where
  | tip
  | join (left right : Shape)
  deriving DecidableEq, Repr

open Shape

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

def mass : Shape → ℕ
  | tip => 1
  | join p q => mass p + mass q

def span : Shape → ℕ
  | tip => 1
  | join p q => max (span p) (span q) + 1

def gap (t : Shape) := mass t - span t

def Comb (t : Shape) := span t = mass t

lemma positive (t : Shape) : 0 < mass t := by
  induction t <;> simp only [mass] <;> omega

lemma bounds (t : Shape) : 1 ≤ span t ∧ span t ≤ mass t := by
  induction t <;> simp only [mass,span] <;> omega

lemma single : mass t = 1 ↔ t = tip := by
  cases t with
  | tip => simp [mass]
  | join p q => have := positive p; have := positive q; simp only [mass]; simp; omega

lemma no_gap : gap t = 0 ↔ Comb t := by
  have := bounds t
  unfold gap Comb
  omega

lemma comb : Comb (join p q) ↔ (p = tip ∧ Comb q) ∨ (q = tip ∧ Comb p) := by
  have := bounds p
  have := bounds q
  rw [←single,←single]
  unfold Comb
  rw [span,mass]
  omega

inductive Minor : Shape → Shape → Prop where
  | refl (t : Shape) : Minor t t
  | left {u p q : Shape} : Minor u p → Minor u (join p q)
  | right {u p q : Shape} : Minor u q → Minor u (join p q)
  | both {u v p q : Shape} : Minor u p → Minor v q → Minor (join u v) (join p q)
  | trans {u v t : Shape} : Minor u v → Minor v t → Minor u t

lemma Minor.le (a : Minor u t) : mass u ≤ mass t := by
  induction a <;> first | omega | (simp only [mass]; omega)

lemma singleton (t : Shape) : Minor tip t := by
  induction t with
  | tip => exact .refl _
  | join p q ih _ => exact .left ih

theorem caterpillar (t : Shape) : ∃ u, Minor u t ∧ Comb u ∧ mass u = span t := by
  induction t with
  | tip => exact ⟨tip,.refl _,rfl,rfl⟩
  | join p q l h =>
    rcases le_total (span p) (span q) with a|a
    · obtain ⟨v,i,j,g⟩ := h
      exact ⟨_,.both (singleton p) i,comb.mpr (.inl ⟨rfl,j⟩),
        by rw [mass,mass,span,g,max_eq_right a,add_comm]⟩
    obtain ⟨v,i,j,g⟩ := l
    exact ⟨_,.both i (singleton q),comb.mpr (.inr ⟨rfl,j⟩),
      by rw [mass,mass,span,g,max_eq_left a]⟩

#print axioms comb
#print axioms caterpillar
end Bounds562.Step
