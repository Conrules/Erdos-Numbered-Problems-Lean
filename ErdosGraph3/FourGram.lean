import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ErdosGraph3.FourInitial

/-!
# Sum-of-squares proof for the three column kernels

For each fixed root colour, a positive multiple of each kernel is
the Gram matrix of its own rows. The factors are 20, 144 and 20.
-/

namespace Bounds811.Four
open Finset
abbrev MatrixFn := C → Col → Col → ℤ

def Invariant (F : MatrixFn) : Prop :=
  ∀ (σ : Equiv.Perm C) a p q, F (σ a) (colourPair σ p) (colourPair σ q) = F a p q

theorem contract_perm {F : MatrixFn} (inv : Invariant F)
    (σ : Equiv.Perm C) (a : C) (p q : Col) :
    contract F (σ a) (colourPair σ p) (colourPair σ q) = contract F a p q := by
  rw [contract_sum,contract_sum]
  symm
  refine Fintype.sum_equiv (σ.prodCongr σ) _ _ fun v => ?_
  change F a p v * F a q v =
    F (σ a) (colourPair σ p) (colourPair σ v) * F (σ a) (colourPair σ q) (colourPair σ v)
  rw [inv σ,inv σ]

theorem gram {F : MatrixFn} {s : ℤ} (inv : Invariant F) (init : Initial F s)
    (a : C) (p q : Col) :
    ∑ v : Col, F a p v * F a q v = s*F a p q := by
  rw [← contract_sum]
  obtain ⟨σ,ha,hb,hc,hd,he,_⟩ := normalize a p.1 p.2 q.1 q.2 0
  rw [← contract_perm inv σ,← inv σ a p q]
  have eq : σ a = 0 := le_antisymm ha (Fin.zero_le _)
  obtain ⟨i,hi⟩ := lowered _ _ hb
  obtain ⟨j,hj⟩ := lowered _ _ hc
  obtain ⟨k,hk⟩ := lowered _ _ hd
  obtain ⟨l,hl⟩ := lowered _ _ he
  unfold colourPair
  rw [eq,← hi,← hj,← hk,← hl]
  exact beq_iff_eq.mp (init i j k l)

def qform (F : MatrixFn) (a : C) (g : Col → ℤ) :=
  ∑ p, ∑ q, g p*g q*F a p q

theorem qform_nonneg {F : MatrixFn} {s : ℤ} (inv : Invariant F) (init : Initial F s)
    (pos : 0 < s) (a : C) (g : Col → ℤ) : 0 ≤ qform F a g := by
  have part : ∀ p q, s*(g p*g q*F a p q) =
      ∑ v, (g p*F a p v)*(g q*F a q v) := by
    intro p q
    rw [show s*(g p*g q*F a p q) = g p*g q*(s*F a p q) by ring,
      ← gram inv init,mul_sum]
    exact sum_congr rfl fun v _ => by ring
  have e : s*qform F a g = ∑ v, (∑ p, g p * F a p v)^2 := by
    unfold qform
    simp_rw [mul_sum,part]
    have c : ∀ p, ∑ q, ∑ v, (g p*F a p v)*(g q*F a q v) =
        ∑ v, ∑ q, (g p*F a p v)*(g q*F a q v) := fun _ => sum_comm
    simp_rw [c]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => by rw [sq,sum_mul_sum]
  apply le_of_mul_le_mul_left _ pos
  rw [mul_zero,e]
  exact sum_nonneg fun v _ => sq_nonneg _

theorem kernel_nonneg (a : C) (g : Col → ℤ) : 0 ≤ qform kernel a g := by
  have e : qform kernel a g = 444917*qform spoke a g +
      169400*qform evenPart a g + 601370*qform oddPart a g := by
    unfold qform
    simp only [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    unfold kernel
    ring
  rw [e]
  have h := qform_nonneg spoke_perm spoke_init (by decide) a g
  have i := qform_nonneg even_perm even_init (by decide) a g
  have j := qform_nonneg odd_perm odd_init (by decide) a g
  linarith

#print axioms kernel_nonneg
end Bounds811.Four
