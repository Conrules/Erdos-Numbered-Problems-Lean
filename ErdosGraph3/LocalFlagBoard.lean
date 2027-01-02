import ErdosGraph3.LocalDensityFour

/-!
# Flags in a symmetric incidence system

We adapt the flag construction of D. Bradač for the first
two exponents of Erdős 667. We use a dyadic counting argument
that needs only degree and codegree hypotheses at this stage.

Reference: https://arxiv.org/abs/2605.28793, Section 2.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

def nbr (I : X → X → Prop) (T : Finset X) (x : X) := T.filter (I x)

omit [Fintype X] in
@[simp] lemma mem_nbr {I : X → X → Prop} : y ∈ nbr I T x ↔ y ∈ T ∧ I x y := mem_filter

/-- A symmetric incidence relation with a uniform degree and a codegree cap.
Reflexive pairs are permitted. -/
structure Board (X : Type) [Fintype X] (q N : ℕ) where
  I : X → X → Prop
  symm : ∀ x y, I x y ↔ I y x
  base : 4 ≤ q
  size : Fintype.card X ≤ N
  degree : ∀ x, q * #(nbr I univ x) = N
  common : ∀ x y, x ≠ y → q^2 * #(nbr I univ x ∩ nbr I univ y) ≤ N

namespace Board
variable (B : Board X q N)

abbrev Flag := {p : X × X // B.I p.1 p.2}

def edges (T A : Finset X) := (T ×ˢ A).filter (fun p => B.I p.1 p.2)

lemma mem_edges {p : X × X} : p ∈ B.edges T A ↔ p.1 ∈ T ∧ p.2 ∈ A ∧ B.I p.1 p.2 := by
  simp [edges,and_assoc]

lemma flags_card : Fintype.card B.Flag = #(B.edges univ univ) := by
  rw [edges,univ_product_univ]
  exact Fintype.card_subtype _

lemma edges_sum (T A : Finset X) :
    #(B.edges T A) = ∑ x ∈ T, #(nbr B.I A x) := by
  have b (x : X) (t : x ∈ T) :
      #((B.edges T A).filter (fun p => p.1 = x)) = #(nbr B.I A x) := by
    have e : (B.edges T A).filter (fun p => p.1 = x) = (nbr B.I A x).image (Prod.mk x) := by
      ext ⟨y,z⟩
      simp only [mem_filter,mem_edges,mem_image,mem_nbr,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_,i,j⟩,rfl⟩
        exact ⟨z,⟨i,j⟩,rfl,rfl⟩
      rintro ⟨u,⟨a,c⟩,rfl,rfl⟩
      exact ⟨⟨t,a,c⟩,rfl⟩
    rw [e,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  rw [← sum_congr rfl b]
  exact card_eq_sum_card_fiberwise (f := Prod.fst) fun _ a => ((mem_edges B).mp a).1

theorem flag_degree : q * Fintype.card B.Flag = Fintype.card X * N := by
  rw [flags_card,edges_sum,mul_sum]
  simp only [B.degree,sum_const,smul_eq_mul,card_univ]

theorem flag_size : Fintype.card B.Flag ≤ N^2 := by
  have a : Fintype.card B.Flag ≤ q * Fintype.card B.Flag :=
    Nat.le_mul_of_pos_left _ (by have := B.base;omega)
  rw [B.flag_degree] at a
  rw [sq]
  exact a.trans (Nat.mul_le_mul_right _ B.size)

end Board

#print axioms Board.edges_sum
#print axioms Board.flag_degree
#print axioms Board.flag_size
end Bounds667.Flags
