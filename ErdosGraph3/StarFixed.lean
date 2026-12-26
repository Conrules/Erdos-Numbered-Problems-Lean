import ErdosGraph3.StarSplit

/-!
# The fixed-vertex count forces a square

The balance identity forces every fixed vertex to touch
the moved set. After substitution, the degree minus three
is a square.
-/

noncomputable section
namespace Bounds552.Two
open Finset SimpleGraph
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {S : Finset V}

theorem square_count {f a n : ℕ} (lt : f < n) (le : a ≤ f)
    (sz : n = (m+1)*m+1+2)
    (balance : (a:ℝ)*(2*(m:ℝ)+1-f) = (n:ℝ)-f) : ∃ i : ℤ, i^2 = (m:ℤ)-2 := by
  have b : (f:ℝ) < n := by exact_mod_cast lt
  have p : 0 < 2*(m:ℝ)+1-f := by
    by_contra! bad
    have t := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) a) bad
    linarith only [b,t,balance]
  rw [sz] at balance
  push_cast at balance
  have e : a = f := by
    by_contra ne
    have z : (a:ℝ)+1 ≤ f := by exact_mod_cast (show a+1 ≤ f by omega)
    have v := mul_le_mul_of_nonneg_right z p.le
    linarith only [balance,v,sq_nonneg (2*(f:ℝ)-2*m-3)]
  rw [e] at balance
  refine ⟨(f:ℤ)-m-1,?_⟩
  have u : ((f:ℝ)-m-1)^2 = (m:ℝ)-2 := by linarith only [balance]
  exact_mod_cast u

theorem Split.square (a : Split G S) (h : Near G m 2) (ne : ∃ v, v ∉ S) :
    ∃ i : ℤ, i^2 = (m:ℤ)-2 := by
  have sub : active G S ⊆ S := filter_subset _ _
  have sz : #S < Fintype.card V := by
    obtain ⟨v,hv⟩ := ne
    exact card_lt_univ_of_notMem hv
  exact square_count sz (card_le_card sub) h.size (a.balance h)

#print axioms Split.square
end Bounds552.Two
