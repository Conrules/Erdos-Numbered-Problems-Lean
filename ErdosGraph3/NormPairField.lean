import ErdosGraph3.NormPairRows

/-!
# Labels over a quadratic extension of a prime field

Use the nonzero elements of the prime subfield. Multiplying
a nonzero element by its Frobenius conjugate gives an
invertible label, hence every row has the predicted size.
-/

noncomputable section
namespace Bounds714.Norm
open Finset SimpleGraph
open scoped Classical

variable {K I : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {p q n r : ℕ}

abbrev Label (K : Type) [Field K] := (↥(⊥ : Subfield K))ˣ

def coeff (K : Type) [Field K] (i : Label K) : K := (i.val : K)

lemma coeff_inj (K : Type) [Field K] : Function.Injective (coeff K) :=
  fun _ _ e => Units.ext (Subtype.ext e)

lemma coeff_ne (i : Label K) : coeff K i ≠ 0 := by
  intro b
  exact i.ne_zero (Subtype.ext b)

variable (p : ℕ) [Fact p.Prime] [CharP K p]

lemma fixed [Fintype K] (m : Fintype.card K = p^2) (x : K) :
    N (frobenius K p) x ∈ (⊥ : Subfield K) := by
  rw [Subfield.mem_bot_iff_pow_eq_self K p,N,frobenius_def,mul_pow,
    ← pow_mul,← sq,← m,FiniteField.pow_card,mul_comm]

theorem full [Fintype K] (m : Fintype.card K = p^2) :
    Full (frobenius K p) (coeff K) := by
  intro i z u
  let b : ↥(⊥ : Subfield K) := ⟨N (frobenius K p) z,fixed p m z⟩
  have j : b ≠ 0 := fun k => ne u (congrArg Subtype.val k)
  refine ⟨i⁻¹ * Units.mk0 b j,?_⟩
  have w : b = i.val * (i⁻¹ * Units.mk0 b j : Label K).val := by
    rw [Units.val_mul,← mul_assoc,Units.mul_inv,one_mul]
    rfl
  exact congrArg (fun x : ↥(⊥ : Subfield K) => (x:K)) w

theorem card_labels (K : Type) [Field K] [CharP K p] [Fintype (↥(⊥ : Subfield K))] :
    Fintype.card (Label K) = p-1 := by
  rw [Fintype.card_units,← Nat.card_eq_fintype_card,Subfield.card_bot K p]

#print axioms fixed
#print axioms full
#print axioms card_labels
end Bounds714.Norm
