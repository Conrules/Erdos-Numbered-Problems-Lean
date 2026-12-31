import ErdosGraph3.NormPairLoops
import ErdosGraph3.BalancedSharp

/-!
# Finite lower bound for the Thomsen graph

For every prime p use the graph of order p³−p². The loop
estimate keeps terms through order p³, giving the explicit
lower bound (p⁵−p⁴−p³+1)/2.
-/

noncomputable section
namespace Bounds714.Norm
open Finset SimpleGraph
open scoped Classical

variable {K I : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {p q n r : ℕ}

def order (p : ℕ) := p^2*(p-1)

lemma order_eq (h : 1 ≤ p) : order p + p^2 = p^3 := by
  rw [order,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h,pow_succ p 2]

lemma calc_size (h : 1 ≤ p) :
    p^5 + 1 + (p-1)*(p+1) = order p * (p^2-1) + p^4 + p^3 := by
  have z : 1 ≤ p^2 := Nat.one_le_pow 2 p h
  rw [order,← Int.ofNat_inj]
  push_cast [Int.ofNat_sub h, Int.ofNat_sub z]
  ring

theorem prime_case (h : p.Prime) :
    p^5 + 1 ≤ 2 * exPair (order p) 3 + p^4 + p^3 := by
  let : Fact p.Prime := ⟨h⟩
  let F := GaloisField p 2
  let : Fintype F := Fintype.ofFinite F
  let : Fintype (↥(⊥ : Subfield F)) := Subfield.fintypeBot F p
  let σ := frobenius F p
  have z : Fintype.card F = p^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p 2 (by decide)
  have y : Fintype.card (Label F) = p-1 := card_labels p F
  have u : Fintype.card (F × Label F) = order p := by rw [Fintype.card_prod,z,y,order]
  have b := accounting (coeff_ne (K := F)) (coeff_inj F) (full p z)
  have i := loop_bound p (coeff_ne (K := F))
  have a := card_edgeFinset_le_extremalNumber (free σ (coeff_ne (K := F)) (coeff_inj F))
  rw [u,z] at b
  rw [y] at i
  rw [u] at a
  have t := calc_size h.one_le
  unfold exPair
  unfold σ at a
  omega

#print axioms order_eq
#print axioms calc_size
#print axioms prime_case
end Bounds714.Norm
