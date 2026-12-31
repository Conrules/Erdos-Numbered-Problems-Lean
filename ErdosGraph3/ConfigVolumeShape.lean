import ErdosGraph3.ConfigVolumeProduct

/-!
# Exact capacity of a complete partite host on v points

Allocate one extra point to v mod r of the parts. The
resulting part sizes attain the universal product bound,
including when v is below r.
-/

noncomputable section
namespace Bounds1157.Volume
open Finset Filter Bounds1158 Bounds1157.Sample
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}


lemma upper (p : 0 < r) (f : Fin r → ℕ) (b : ∑ i, f i ≤ v) :
    ∏ i, f i ≤ volume r v := by
  by_cases e : ∏ i, f i = 0
  · rw [e]; exact Nat.zero_le _
  have l (i) (_ : i ∈ (univ : Finset (Fin r))) : 1 ≤ f i := by
    by_contra! h
    exact e (prod_eq_zero (mem_univ i) (by omega))
  have j := (sum_le_sum l).trans b
  have d : r ≤ v := by simpa using j
  exact product p (Nat.div_pos d p) f b

theorem shape (p : 0 < r) (v : ℕ) :
    ∃ f : Fin r → ℕ, (∀ i, f i ≤ v/r+1) ∧ (∑ i, f i) = v ∧
      (∏ i, f i) = volume r v := by
  obtain ⟨D,_,m⟩ := exists_subset_card_eq
    (show v%r ≤ #(univ : Finset (Fin r)) by simpa using (Nat.mod_lt v p).le)
  let f := fun i => if i ∈ D then v/r+1 else v/r
  have i (x) (b : x ∈ D) : f x = v/r+1 := if_pos b
  have j (x) (b : x ∈ Dᶜ) : f x = v/r := if_neg (mem_compl.mp b)
  have a := (Nat.mod_lt v p).le
  refine ⟨f,fun x => by unfold f; split <;> omega,?_,?_⟩
  · rw [← sum_add_sum_compl D,sum_congr rfl i,sum_congr rfl j,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,card_compl,m,Fintype.card_fin,
      Nat.sub_mul,mul_add,mul_one]
    have y := Nat.mul_le_mul_right (v/r) a
    have := Nat.mod_add_div v r
    omega
  · rw [← prod_mul_prod_compl D,prod_congr rfl i,prod_congr rfl j,
      prod_const,prod_const,card_compl,m,Fintype.card_fin,volume,mul_comm]

#print axioms upper
#print axioms shape
end Bounds1157.Volume
