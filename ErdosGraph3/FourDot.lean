import ErdosGraph3.FourFlags
import Mathlib.Algebra.BigOperators.Fin

/-! # Finite sums for the Gram tests -/

namespace Bounds811.Four
open Finset

def dot11 (f : C → ℤ) : ℤ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10

theorem dot11_sum (f : C → ℤ) : dot11 f = ∑ i, f i := by
  unfold C at *
  unfold dot11
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  simp only [add_assoc]
  rfl

def contract (F : C → Col → Col → ℤ) (a : C) (p q : Col) : ℤ :=
  dot11 fun i => dot11 fun j => F a p (i,j) * F a q (i,j)

theorem contract_sum (F : C → Col → Col → ℤ) (a : C) (p q : Col) :
    contract F a p q = ∑ v : Col, F a p v * F a q v := by
  simp only [contract,dot11_sum,Fintype.sum_prod_type]

def test (F : C → Col → Col → ℤ) (scale : ℤ) (b c d e : C) : Bool :=
  contract F 0 (b,c) (d,e) == scale*F 0 (b,c) (d,e)

end Bounds811.Four
