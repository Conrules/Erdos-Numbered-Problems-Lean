import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.NoncommRing

/-!
# A matrix lifting lemma for the defect-two argument

Work with integral matrices and reduction modulo 2. If T^2
is twice U, multiplication by U carries the mod-two kernel
of T into the image of T. The matrix statement below avoids
any choice of a basis for that kernel.
-/

noncomputable section
namespace Bounds552.Two
open Matrix
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev ZMat (V : Type) := Matrix V V ℤ
abbrev FMat (V : Type) := Matrix V V (ZMod 2)
abbrev red : ZMat V →+* FMat V := (Int.castRingHom _).mapMatrix

theorem lift_red (M : FMat V) : ∃ A : ZMat V, red A = M := by
  choose f hf using (fun i j => ZMod.intCast_surjective (M i j))
  exact ⟨Matrix.of f,Matrix.ext fun i j => hf i j⟩

theorem half {A : ZMat V} (zero : red A = 0) : ∃ B, A = B+B := by
  have div (i j : V) : ∃ b : ℤ, A i j = b+b := by
    have e : (A i j : ZMod 2) = 0 := congrArg (fun m : FMat V => m i j) zero
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp e
    exact ⟨b,by simpa only [Nat.cast_ofNat,two_mul] using hb⟩
  choose f g using div
  exact ⟨Matrix.of f,Matrix.ext fun i j => g i j⟩

omit [Fintype V] [DecidableEq V] in
theorem twice_cancel {A B : ZMat V} (h : A+A = B+B) : A = B := by
  ext i j
  have t : A i j + A i j = B i j + B i j := congrArg (fun m : ZMat V => m i j) h
  omega

theorem generalized_inverse (T : FMat V) : ∃ X, T*X*T = T := by
  let f := Matrix.toLin' T
  obtain ⟨i,hi⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  obtain ⟨X,hX⟩ := Matrix.toLin'.surjective (i.comp p)
  refine ⟨X,Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro x
  rw [toLin'_mul_apply,toLin'_mul_apply,hX,LinearMap.comp_apply]
  have a : p (f x) = f.rangeRestrict x :=
    LinearMap.congr_fun hp (f.rangeRestrict x)
  rw [show toLin' T = f by rfl,a]
  exact congrArg Subtype.val (LinearMap.congr_fun hi (f.rangeRestrict x))

theorem lift_kernel {T U : ZMat V} (sq : T*T = U+U)
    {H : FMat V} (h : red T * H = 0) :
    ∃ Y : FMat V, red T * Y = red U * H := by
  obtain ⟨A,rfl⟩ := lift_red H
  obtain ⟨B,hb⟩ := half (A := T*A) (by rw [map_mul,h])
  have e : T*B = U*A := by
    apply twice_cancel
    rw [← mul_add,← hb,← mul_assoc,sq,add_mul]
  exact ⟨red B,by rw [← map_mul,e,map_mul]⟩

#print axioms generalized_inverse
#print axioms lift_kernel
end Bounds552.Two
