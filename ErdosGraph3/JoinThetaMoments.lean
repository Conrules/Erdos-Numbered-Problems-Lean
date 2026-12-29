import ErdosGraph3.JoinThetaTotal

/-!
# Eliminating the degree second moment

The full fourth moment controls the second moment after
multiplication by m²/n³. This lets the overlap term enter
the final bound with a strictly smaller power of n.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

structure Moments (n m K D R T P Q : ℕ) : Prop where
  first : m^2 ≤ n*R
  next : R^2 ≤ n^2*T
  full : T ≤ P+Q+D*R
  high : P^3 ≤ K*m*n*R*T
  low : Q^3 ≤ 64*K*T*R^2

variable {n m K D R T P Q : ℕ}

lemma Moments.second (h : Moments n m K D R T P Q) : m^2*R ≤ n^3*T := by
  calc
    _ ≤ n*R*R := Nat.mul_le_mul_right R h.first
    _ = n*R^2 := by ring
    _ ≤ n*(n^2*T) := Nat.mul_le_mul_left _ h.next
    _ = _ := by ring

lemma Moments.fourth (h : Moments n m K D R T P Q) : m^4 ≤ n^4*T := by
  calc
    _ ≤ n*R*m^2 := by rw [show m^4 = m^2*m^2 by ring]; exact Nat.mul_le_mul_right _ h.first
    _ = n*(m^2*R) := by ring
    _ ≤ n*(n^3*T) := Nat.mul_le_mul_left _ h.second
    _ = _ := by ring

theorem Moments.principal (h : Moments n m K D R T P Q) :
    m^5*P^3 ≤ K*n^8*T^3 := by
  calc
    _ ≤ m^5*(K*m*n*R*T) := Nat.mul_le_mul_left _ h.high
    _ = K*n*T*(m^4*(m^2*R)) := by ring
    _ ≤ K*n*T*((n^4*T)*(n^3*T)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h.fourth h.second)
    _ = _ := by ring

theorem Moments.remainder (h : Moments n m K D R T P Q) :
    m^4*Q^3 ≤ 64*K*n^6*T^3 := by
  calc
    _ ≤ m^4*(64*K*T*R^2) := Nat.mul_le_mul_left _ h.low
    _ = 64*K*T*(m^2*R)^2 := by ring
    _ ≤ 64*K*T*(n^3*T)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.second _)
    _ = _ := by ring

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {t k : ℕ}

theorem moments (ht : 0 < t) (free : ¬cone t k ⊑ G) :
    Moments (Fintype.card V) (2*G.edgeSet.ncard) (coeff t) (linear t k)
      (Join.second G) (Join.fourth G) (leading G t k) (error G t k) :=
  ⟨first_sq G,second_sq G,total G t k,leading_cube ht free,error_cube ht free⟩

#print axioms Moments.principal
#print axioms Moments.remainder
#print axioms moments
end Bounds766.Join
