import ErdosGraph3.CubeMinusEdgeCharge

/-!
# A weighted walk inequality

Charge each directed edge for the contribution of its
initial vertex to the errors. The sum of the charges is at
least three times the second moment of the degree sequence
plus twice the weighted triangle count.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

open Real
variable {d t m C E L N R : ℝ}

variable {X Y : ℝ}

def price (G : SimpleGraph V) (x : V) : ℝ :=
  (D G x:ℝ)*(3+8*√(D G x))

lemma paid (no : ¬cutCube ⊑ G) :
    3*(second G:ℝ) + 2*triSum G ≤ ∑ x, ∑ _y ∈ ns G x, price G x := by
  simp only [second,triSum,Nat.cast_sum,Nat.cast_pow,Nat.cast_mul,
    Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [sum_const,nsmul_eq_mul,price]
  change _ ≤ (D G x:ℝ)*_
  linarith only [mul_le_mul_of_nonneg_left (triangles no x) (Nat.cast_nonneg (D G x))]

lemma flat (G : SimpleGraph V) (t : ℝ) :
    ∑ x, ∑ _y ∈ ns G x, t = (volume G:ℝ)*t := by
  simp only [sum_const,nsmul_eq_mul,← Finset.sum_mul,volume,Nat.cast_sum,D]

theorem payment (no : ¬cutCube ⊑ G) (hx : 64 ≤ X) (hy : Y^2 = X) (y : 0 ≤ Y)
    (lo : ∀ v, 7*X ≤ 10*D G v) (hi : ∀ v, 1024*(D G v:ℝ) ≤ X^2) :
    6*X^2*volume G + 3*second G + 2*triSum G ≤ (walks G:ℝ) +
      2*Fintype.card V*(√2*X)^3 + 520*X*Y*volume G := by
  have h (a b : V) (e : b ∈ ns G a) :
      6*X^2 + price G a ≤ (D G a:ℝ)*D G b + (√2*X)^3/D G a +
        (√2*X)^3/D G b + 520*X*Y :=
    pay (dpos (mem_ns.mp e)) (dpos (mem_ns.mp e).symm) hx hy y (hi a) (lo b)
  have s := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := ns G a) (h a)
  simp only [sum_add_distrib,flat] at s
  rw [reverse_sum G (fun _ z => (√2*X)^3/D G z)] at s
  have m : ∑ x, ∑ z ∈ ns G x, (D G x:ℝ)*D G z = walks G := by simp [walks]
  rw [m] at s
  have x : 0 < X := by linarith
  linarith only [s,paid no,inverse_sum G (show 0 ≤ √2*X by positivity)]

#print axioms paid
#print axioms payment
end Bounds766.EdgeCube
