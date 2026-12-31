import ErdosGraph3.NormPairProjectCount
import ErdosGraph3.NormPairProjectField
import ErdosGraph3.NormPairCount

/-!
# A lower bound at every intermediate order

For a prime power q and 0 ≤ r ≤ q−1, take r distinct points at
infinity. The resulting q²(q−1)+r vertices support at least
q²(q−1)(q²−1)/2 + rq² edges without a three-by-three copy.
-/

noncomputable section
namespace Bounds714.Norm.Project
open Finset SimpleGraph Bounds567.Packing
open scoped Classical

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {p q n r : ℕ} {σ : K →+* K}

theorem estimate [Fintype F] [Fintype K] (e : Nat.card K = Nat.card F ^ 2)
    (g : ∀ z, σ z = z ^ Nat.card F) (y : Nat.card F = q) (i : r ≤ q-1) :
    order q * (q^2-1) + 2*r*q^2 ≤ 2*exPair (order q+r) 3 := by
  have b : Fintype.card Fˣ = q-1 := by rw [Fintype.card_units,Fintype.card_eq_nat_card,y]
  have c : Fintype.card K = q^2 := by rw [Fintype.card_eq_nat_card,e,y]
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card Fˣ by rwa [b,Fintype.card_fin])
  have z := count (nz (K := K)) (inj F K) (all_labels e g) t
  have a := card_edgeFinset_le_extremalNumber (free σ (nz (K := K)) (inj F K) t)
  rw [c,b,Fintype.card_fin] at z
  rw [Fintype.card_sum,Fintype.card_prod,c,b,Fintype.card_fin] at a
  exact z.ge.trans (Nat.mul_le_mul_left _ a)

theorem over_field (F : Type) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (y : Nat.card F = q) (i : r ≤ q-1) :
    order q * (q^2-1) + 2*r*q^2 ≤ 2*exPair (order q+r) 3 := by
  let K := FiniteField.Extension F p 2
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  let σ : K →+* K := (FiniteField.Extension.frob F p 2).toRingEquiv.toRingHom
  exact estimate (σ := σ) (FiniteField.natCard_extension F p 2)
    (fun z => FiniteField.Extension.frob_apply F p 2) y i

theorem interval (h : IsPrimePow q) (i : r ≤ q-1) :
    order q * (q^2-1) + 2*r*q^2 ≤ 2*exPair (order q+r) 3 := by
  obtain ⟨p,m,w,b,z⟩ := (isPrimePow_nat_iff q).mp h
  let : Fact p.Prime := ⟨w⟩
  exact over_field (GaloisField p m) p ((GaloisField.card p m b.ne').trans z) i

#print axioms estimate
#print axioms over_field
#print axioms interval
end Bounds714.Norm.Project
