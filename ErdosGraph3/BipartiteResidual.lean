import ErdosGraph3.BipartitePartition
import ErdosGraph3.StarMatrix

/-!
# The residual matrix on the low class

Write A for the adjacency matrix and l for the indicator of
the low class. Put F = tJ - ll' and E = (tm+1)I + F - A^2.
Then E is symmetric, supported on the low class, with zero
diagonal and zero row sums. The equitable partition implies
that A commutes with E. Multiplying the defining identity
by E gives A^2 E + E^2 = (tm+1)E.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}
variable {H : Finset V} {b : ℕ}

abbrev adj (G : SimpleGraph V) [DecidableRel G.Adj] := G.adjMatrix ℝ

def fill (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) : Matrix V V ℝ :=
  Matrix.of fun x y => (t:ℝ) - drop G m t x * (drop G m t y : ℝ)

def rem (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) : Matrix V V ℝ :=
  Matrix.of fun x y => (lack G m t x y : ℝ) - drop G m t x * (drop G m t y : ℝ)

theorem rem_swap (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (x y : V) :
    rem G m t x y = rem G m t y x := by
  by_cases a : x = y
  · rw [a]
  simp only [rem,Matrix.of_apply,lack,if_neg a,if_neg (Ne.symm a),co_comm G x y,mul_comm]

theorem Frame.zero_diag (h : Frame G m t b H) (x : V) : rem G m t x x = 0 := by
  by_cases a : x ∈ H <;> simp [rem,lack,h.drop_eq,a]

theorem Frame.support (h : Frame G m t b H) (hx : x ∈ H) (y : V) :
    rem G m t x y = 0 := by simp [rem,h.saturated hx,h.drop_eq,hx]

theorem Frame.zero_sum (h : Frame G m t b H) (x : V) : ∑ y, rem G m t x y = 0 := by
  have u : ∑ y, drop G m t y = #Hᶜ := Nat.add_right_cancel (h.sum_drop.trans h.card_low.symm)
  simp only [rem,Matrix.of_apply,sum_sub_distrib,← mul_sum]
  rw [← Nat.cast_sum,← Nat.cast_sum,u]
  change (loss G m t x : ℝ) - _ = _
  rw [h.sum_lack,Nat.cast_mul,sub_self]

theorem Frame.annihilate (h : Frame G m t b H) : fill G m t * rem G m t = 0 := by
  ext x y
  rw [Matrix.mul_apply,Matrix.zero_apply]
  have a (z : V) (_ : z ∈ univ) :
      fill G m t x z * rem G m t z y =
        ((t:ℝ) - drop G m t x) * rem G m t y z := by
    by_cases e : z ∈ H
    · rw [rem_swap G m t y z,h.support e,mul_zero,mul_zero]
    rw [rem_swap G m t z y]
    simp only [fill,Matrix.of_apply,h.drop_eq z,if_neg e,Nat.cast_one,mul_one]
  rw [sum_congr rfl a,← mul_sum,h.zero_sum,mul_zero]

theorem Frame.left_fill (h : Frame G m t b H) (x y : V) :
    ∑ z ∈ G.neighborFinset x, fill G m t z y =
      ((top m t:ℝ) - drop G m t x)*t -
      ((t:ℝ) - b*(drop G m t x:ℝ)) * drop G m t y := by
  have d : ∑ z ∈ G.neighborFinset x, drop G m t z = hit G Hᶜ x := by
    simp_rw [h.drop_eq,mark_count]
  have f : (G.degree x:ℝ) + drop G m t x = top m t := by exact_mod_cast h.deg_drop x
  have e : (hit G Hᶜ x : ℝ) + b*(drop G m t x:ℝ) = t := by exact_mod_cast h.equitable x
  simp only [fill,Matrix.of_apply,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,
    ← Nat.cast_sum,d,card_neighborFinset_eq_degree]
  rw [eq_sub_of_add_eq f,eq_sub_of_add_eq e]

theorem Frame.comm_fill (h : Frame G m t b H) :
    adj G * fill G m t = fill G m t * adj G := by
  ext x y
  rw [adj,G.adjMatrix_mul_apply,G.mul_adjMatrix_apply,h.left_fill]
  have v (z : V) (_ : z ∈ G.neighborFinset y) :
      fill G m t x z = fill G m t z x := by simp [fill,mul_comm]
  rw [sum_congr rfl v,h.left_fill]
  ring

theorem Frame.square [DecidableEq V] (h : Frame G m t b H) :
    adj G * adj G + rem G m t =
      ((t*m+1:ℕ):ℝ) • (1 : Matrix V V ℝ) + fill G m t := by
  ext x y
  rw [Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  have u : (adj G * adj G) x y = (co G x y : ℝ) := Bounds552.counts _ _ _
  rw [u,rem,fill,Matrix.of_apply,Matrix.of_apply,← add_sub_assoc,← Nat.cast_add,h.entry]
  by_cases a : x = y <;> simp [a]
  ring

theorem Frame.comm (h : Frame G m t b H) :
    adj G * rem G m t = rem G m t * adj G := by
  rw [eq_sub_of_add_eq' h.square,mul_sub,sub_mul,mul_add,add_mul,Matrix.mul_smul,
    Matrix.smul_mul,one_mul,mul_one,h.comm_fill,mul_assoc]

theorem Frame.identity (h : Frame G m t b H) :
    (adj G * adj G) * rem G m t + rem G m t * rem G m t =
      ((t*m+1:ℕ):ℝ) • rem G m t := by
  rw [← add_mul,h.square,add_mul,h.annihilate,add_zero,Matrix.smul_mul,one_mul]

#print axioms Frame.comm
#print axioms Frame.identity
end Bounds558.Extremal
