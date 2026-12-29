import ErdosGraph3.ForcingMin
import ErdosGraph3.PackStars
import Mathlib.Algebra.Order.Chebyshev

/-!
# A finite bound for Erdős 766 via counting stars

The standard Kővári–Sós–Turán argument gives a convenient
integer inequality. Keeping the falling factorial on the right
will also give an explicit test for excluding nonbipartite
minimizers.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

variable {s t d : ℕ} {A : Finset (Fin k)} {B : Finset (Fin n)}

open Bounds567 Bounds567.Packing

theorem exact_star (h : Restricted G (s+1) t) :
    ∑ v, (deg G univ v - s)^(s+1) ≤ n.descFactorial (s+1)*t := by
  have p := h.choose univ univ
  simp only [card_univ,Fintype.card_fin] at p
  rw [Nat.descFactorial_eq_factorial_mul_choose,mul_assoc]
  refine le_trans ?_ (Nat.mul_le_mul_left _ p)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro v _
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  simpa using (deg G univ v).pow_sub_le_descFactorial (s+1)

theorem star_bound (h : Restricted G (s+1) t) :
    (2*G.edgeSet.ncard - n*s)^(s+1) ≤ n^s * (n.descFactorial (s+1)*t) := by
  let f := fun v => deg G univ v - s
  have mean := pow_sum_le_card_mul_sum_pow (f := f) (s := univ)
    (fun v _ => Nat.zero_le (f v)) s
  simp only [card_univ,Fintype.card_fin,Nat.cast_id] at mean
  have base : 2*G.edgeSet.ncard ≤ ∑ v, (f v + s) := by
    rw [edges, ← deg_sum G]
    exact sum_le_sum fun v _ => by dsimp [f]; omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at base
  exact (Nat.pow_le_pow_left (Nat.sub_le_iff_le_add.mpr base) _).trans
    (mean.trans (Nat.mul_le_mul_left _ (exact_star h)))

theorem no_pair_bound (h : ¬ completePair (s+1) (t+1) ⊑ G) :
    (2*G.edgeSet.ncard - n*s)^(s+1) ≤ n^s * (n.descFactorial (s+1)*t) :=
  star_bound (restricted_of_missing le_rfl h)

#print axioms star_bound
#print axioms no_pair_bound
end Bounds766
