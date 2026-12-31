import ErdosGraph3.NormPairCount
import ErdosGraph3.SevenRowsTransfer

/-!
# Padding a prime-order construction

Isolated vertices preserve the forbidden-subgraph condition.
Compare the finite norm-graph estimate to the target at n
when p lies just below the cube root of n.
-/

noncomputable section
namespace Bounds714.Norm
open Finset SimpleGraph
open scoped Classical

variable {K I : Type} [Field K] {σ : K →+* K}
  {a : I → K} {x y z u v w b c d e : K}
  {P Q R X Y Z : K × I} {i j k : I} {p q n r : ℕ}

open Bounds567.Packing

lemma pair_active (p : 0 < r) (x : Fin r ⊕ Fin r) : ∃ y, (completePair r r).Adj x y := by
  cases x with
  | inl x => exact ⟨.inr ⟨0,p⟩,by simp [completePair,completeBipartiteGraph]⟩
  | inr x => exact ⟨.inl ⟨0,p⟩,by simp [completePair,completeBipartiteGraph]⟩

theorem pad (p : 0 < r) (l : q ≤ n) : exPair q r ≤ exPair n r := by
  rw [exPair,← Fintype.card_fin q,extremalNumber_le_iff]
  intro G d no
  let i := Fin.castLEEmb l
  have t : (completePair r r).Free (G.map i) := fun h =>
    no (Bounds766.Seven.reflect_copy (pair_active p) i h)
  have b := card_edgeFinset_le_extremalNumber t
  rw [Fintype.card_fin,← Set.ncard_coe_finset,coe_edgeFinset,edgeSet_map,
    Set.ncard_image_of_injective _ i.sym2Map.injective] at b
  rwa [← Set.ncard_coe_finset,coe_edgeFinset]

theorem compare (h : p.Prime) {a c x : ℝ}
    (ha : 0 < a) (lo : a*x < p) (hi : (p:ℝ) < x) (q : x^3 = (n:ℝ))
    (e : 2 ≤ (a^5-2*c)*x) :
    c*x^5 ≤ (exPair n 3 : ℝ) := by
  have t : 0 < x := lt_of_le_of_lt (Nat.cast_nonneg _) hi
  have y := pow_le_pow_left₀ (Nat.cast_nonneg _) hi.le 3
  have z := pow_le_pow_left₀ (Nat.cast_nonneg _) hi.le 4
  have i : p^3 ≤ n := by rw [q] at y; exact_mod_cast y
  have l : order p ≤ n := by have := order_eq h.one_le; omega
  have m := prime_case h
  have b := pad (by decide : 0 < 3) l
  have f : (p:ℝ)^5+1 ≤ 2*exPair n 3 + (p:ℝ)^4 + (p:ℝ)^3 := by
    exact_mod_cast (show p^5+1 ≤ 2*exPair n 3+p^4+p^3 by omega)
  have g := pow_le_pow_left₀ (by positivity) lo.le 5
  rw [mul_pow] at g
  have v : 1 ≤ x := le_trans (by exact_mod_cast h.one_le : (1:ℝ) ≤ p) hi.le
  linarith only [g,f,y,z,pow_le_pow_right₀ v (by decide : 3 ≤ 4),
    mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ x^4)]

#print axioms pad
#print axioms compare
end Bounds714.Norm
