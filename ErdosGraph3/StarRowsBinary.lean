import ErdosGraph3.StarRowsParity

/-!
# All integer orders in characteristic two

For d < q = 2^k, all orders from dq up to q² allow
minimum degree d with no four-cycle. In the star problem
the lower endpoint for n decreases to d(q−1).
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

variable {q d n N r k m : ℕ}

lemma binary_field (i : k ≠ 0) (u : q = 2^k) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K),
      Fintype.card K = q ∧ (2:K) = 0 := by
  let K := GaloisField 2 k
  let : Fintype K := Fintype.ofFinite _
  refine ⟨K,inferInstance,inferInstance,?_,?_⟩
  · rw [← Nat.card_eq_fintype_card,u]
    exact GaloisField.card 2 k i
  exact_mod_cast CharP.cast_eq_zero K 2

lemma binary_power (i : k ≠ 0) (u : q = 2^k) : IsPrimePow q :=
  (isPrimePow_nat_iff q).mpr ⟨2,k,by decide,by omega,u.symm⟩

theorem binary_witness (i : k ≠ 0) (u : q = 2^k) (l : d < q)
    (a : d*(q-1) ≤ n) (b : n ≤ q^2) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      Fintype.card V = n+d ∧ Thin G ∧ ∀ x, d ≤ G.degree x := by
  by_cases z : d*q ≤ n
  · exact Plane.witness (binary_power i u) z b
  have p : d*q+d ≤ q^2 := by
    nlinarith [Nat.mul_le_mul_right q (show d+1 ≤ q by omega)]
  have t : d*(q-1)+d = d*q := by
    rw [← Nat.mul_succ,show (q-1).succ = q by omega]
  obtain ⟨K,I,J,e,c⟩ := binary_field i u
  obtain ⟨P,w,f,g⟩ := construct (N := n+d) (r := 0) e l (.inr c)
    (by omega) (by omega)
  exact ⟨P,inferInstance,points P,inferInstance,by rw [Fintype.card_coe,w],f,g⟩

theorem binary (i : k ≠ 0) (u : q = 2^k) (l : d < q)
    (a : d*(q-1) ≤ n) (b : n ≤ q^2) : n+d+1 ≤ ramsey n := by
  obtain ⟨V,I,G,J,e,g,f⟩ := binary_witness i u l a b
  exact ramsey_lower e g f

theorem binary_floor (i : k ≠ 0) (u : q = 2^k) (b : n ≤ q^2) :
    n + min (q-1) (n/(q-1)) + 1 ≤ ramsey n := by
  have := (binary_power i u).two_le
  apply binary i u (by omega) _ b
  exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
#print axioms binary_field
#print axioms binary_witness
#print axioms binary
#print axioms binary_floor
end Bounds552.Rows
