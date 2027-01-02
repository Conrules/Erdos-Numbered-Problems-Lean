import ErdosGraph3.BipartiteRandomEdges

/-!
# Weighting all common column subsets

The parameter z is arbitrary and nonnegative. The contribution
of each prescribed column is discounted by one factor k^s.
-/

noncomputable section
namespace Bounds558.Sample
open Finset SimpleGraph Real
open scoped Classical

variable {V I E : Type} {A B : Finset V} {n m k s t j : ℕ} {z x y a b c : ℝ}

lemma expansion (S : Finset V) (z : ℝ) :
    (∑ B ∈ S.powerset, z^#B) = (1+z)^#S := by
  simpa only [prod_const] using (prod_one_add (f:=fun _ : V => z) S).symm

variable [Fintype V] [Fintype I]

def term (A B : Finset V) (i : I) (z : ℝ) (f : Paint V I) : ℝ :=
  if f ∈ prescribed (edges A B) i then z^#B else 0

def weight (A : Finset V) (i : I) (z : ℝ) (f : Paint V I) : ℝ :=
  ∑ B ∈ (univ \ A).powerset, term A B i z f

lemma nonneg (A B : Finset V) (i : I) (p : 0 ≤ z) (f : Paint V I) :
    0 ≤ term A B i z f := by
  unfold term
  split <;> positivity

lemma positive (A : Finset V) (i : I) (p : 0 ≤ z) (f : Paint V I) :
    0 ≤ weight A i z f := sum_nonneg fun _ _ => nonneg _ _ _ p _

lemma piece (i : I) (p : 0 ≤ z) (h : Disjoint A B) :
    ∑ f, term A B i z f ≤ (Fintype.card (Paint V I):ℝ)*
      (z/(Fintype.card I:ℝ)^#A)^#B := by
  have w : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have b := choices (edges A B) i
  rw [edges_card h,pow_mul] at b
  simp only [term,←sum_filter,sum_const,nsmul_eq_mul]
  rw [show (univ.filter fun f => f ∈ prescribed (edges A B) i) =
    prescribed (edges A B) i by ext; simp]
  rw [div_pow,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have d : (#(prescribed (edges A B) i):ℝ) *
      ((Fintype.card I:ℝ)^#A)^#B ≤ Fintype.card (Paint V I) := by exact_mod_cast b
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right d (by positivity)

#print axioms expansion
#print axioms piece
end Bounds558.Sample
