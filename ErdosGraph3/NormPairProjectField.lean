import ErdosGraph3.NormPairRows
import Mathlib.FieldTheory.Finite.Extension

/-!
# Norm labels over an arbitrary finite field

The quadratic extension has q² elements, so the field norm
to the base is the (q+1)-st power. Use all nonzero elements
of the base as labels. There is no restriction on characteristic.
-/

noncomputable section
namespace Bounds714.Norm.Project
open Finset SimpleGraph Bounds567.Packing
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {p q n r : ℕ} {σ : K →+* K}

def label (F K : Type) [Field F] [Field K] [Algebra F K] (i : Fˣ) := algebraMap F K i.val

lemma inj (F K : Type) [Field F] [Field K] [Algebra F K] :
    Function.Injective (label F K) := fun _ _ b => Units.ext ((algebraMap F K).injective b)

lemma nz (i : Fˣ) : label F K i ≠ 0 := (map_ne_zero (algebraMap F K)).mpr i.ne_zero

lemma quotient (u : 1 < q) : (q^2-1)/(q-1) = q+1 := by
  have t : q^2-1 = (q-1)*(q+1) := by
    rw [Nat.sub_mul,one_mul,mul_add,mul_one,sq]
    omega
  rw [t,Nat.mul_div_cancel_left _ (by omega)]

variable [Finite F] [Finite K]

theorem norm_value (e : Nat.card K = Nat.card F ^ 2)
    (g : ∀ z, σ z = z ^ Nat.card F) (z : K) :
    algebraMap F K (Algebra.norm F z) = N σ z := by
  rw [FiniteField.algebraMap_norm_eq_pow,e,quotient Finite.one_lt_card,pow_succ,N,g,mul_comm]

theorem all_labels (e : Nat.card K = Nat.card F ^ 2)
    (g : ∀ z, σ z = z ^ Nat.card F) : Full σ (label F K) := by
  intro i z l
  have w : Algebra.norm F z ≠ 0 := fun h => ne (σ := σ) l (by
    rw [← norm_value e g,h,map_zero])
  refine ⟨i⁻¹ * Units.mk0 (Algebra.norm F z) w,?_⟩
  rw [← norm_value e g,label,label,← map_mul,Units.val_mul,← mul_assoc,
    Units.mul_inv,one_mul]
  rfl

#print axioms inj
#print axioms nz
#print axioms quotient
#print axioms norm_value
#print axioms all_labels
end Bounds714.Norm.Project
