import ErdosGraph3.StarLift

/-!
# A commutator modulo two

For the integral matrix T let T^2 = 2U. If C is a commuting
matrix which agrees with U on the mod-two kernel of T,
then C is a commutator with T after reduction modulo two.
This argument will be combined with averaging along odd
permutation cycles.
-/

noncomputable section
namespace Bounds552.Two

theorem contract {R : Type} [Ring R] {T C X : R} (sq : T*T = 0)
    (inv : T*X*T = T) (comm : T*C = C*T)
    (ker : ∀ H : R, T*H = 0 → ∃ Y, T*Y = C*H) :
    ∃ Z : R, T*Z + Z*T = C := by
  let H := 1 - T*X - X*T
  have e : T*H = 0 := by
    unfold H
    rw [mul_sub,mul_sub,mul_one,← mul_assoc,← mul_assoc,sq,zero_mul,inv,sub_zero,sub_self]
  have f : H*T = 0 := by
    unfold H
    rw [sub_mul,sub_mul,one_mul,inv,mul_assoc,sq,mul_zero,sub_self,sub_self]
  obtain ⟨Y,hy⟩ := ker H e
  refine ⟨C*X + Y*(1-T*X),?_⟩
  have g : (1-T*X)*T = 0 := by rw [sub_mul,one_mul,inv,sub_self]
  have j : H*(1-T*X) = H := by rw [mul_sub,mul_one,← mul_assoc,f,zero_mul,sub_zero]
  rw [mul_add,add_mul,← mul_assoc,comm,← mul_assoc T Y,hy,
    mul_assoc Y,g,mul_zero,add_zero,mul_assoc C H,j]
  unfold H
  noncomm_ring

variable {V : Type} [Fintype V] [DecidableEq V]

theorem commutator {T U C : ZMat V} (sq : T*T = U+U) (comm : T*C = C*T)
    (ker : ∀ H : FMat V, red T * H = 0 → red U * H = red C * H) :
    ∃ X : ZMat V, red (T*X-X*T) = red C := by
  have z (M : FMat V) : M+M = 0 := by
    ext i j
    exact CharTwo.add_self_eq_zero (M i j)
  have a : red T * red T = 0 := by rw [← map_mul,sq,map_add,z]
  have b : red T * red C = red C * red T := by rw [← map_mul,comm,map_mul]
  obtain ⟨X,hx⟩ := generalized_inverse (red T)
  obtain ⟨Y,hy⟩ := contract a hx b (by
    intro H h
    rw [← ker H h]
    exact lift_kernel sq h)
  obtain ⟨Z,rfl⟩ := lift_red Y
  have n : -(red Z * red T) = red Z * red T := neg_eq_of_add_eq_zero_left (z _)
  exact ⟨Z,by rw [map_sub,map_mul,map_mul,sub_eq_add_neg,n,hy]⟩

#print axioms commutator
end Bounds552.Two
