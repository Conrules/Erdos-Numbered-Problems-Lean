import ErdosGraph3.SevenCosetPolar
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card

/-!
# Quotient by the prime subfield

Only the additive structure of the quotient is used. With
|F|=pq the quotient has order q, and the kernel has order p.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]

def line : AddSubgroup F :=
  (ZMod.castHom (dvd_refl p) F).toAddMonoidHom.range

lemma line_card : Nat.card (line p F) = p := by
  let g := (ZMod.castHom (dvd_refl p) F).toAddMonoidHom
  have inj : Function.Injective g := (ZMod.castHom (dvd_refl p) F).injective
  have t := Equiv.ofInjective g inj
  exact (Nat.card_congr t.symm).trans (by rw [Nat.card_eq_fintype_card,ZMod.card])

def reduce : F →+ (F ⧸ line p F) := QuotientAddGroup.mk' _

lemma reduce_ker : Nat.card (reduce p F).ker = p := by
  unfold reduce
  rw [QuotientAddGroup.ker_mk',line_card]

variable [Fintype F]

lemma quotient_card {q : ℕ} (h : Fintype.card F = p*q) :
    Fintype.card (F ⧸ line p F) = q := by
  have e := (line p F).card_eq_card_quotient_mul_card_addSubgroup
  rw [line_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,h,mul_comm p] at e
  exact (Nat.eq_of_mul_eq_mul_right (Fact.out (p := p.Prime)).pos e).symm

theorem reduce_cap : PairCap (polar (reduce p F)) p := by
  have t := polar_cap (reduce p F)
  rw [reduce_ker] at t
  exact t

#print axioms line_card
#print axioms reduce_ker
#print axioms quotient_card
#print axioms reduce_cap
end Bounds766.CosetGraph
