import ErdosGraph3.StarRanks
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Rational projection onto the image of a symmetric matrix

The image and kernel are complementary over the rationals.
Solving E^2 Y = E gives the orthogonal projection P = E Y,
with rational entries. Anything commuting with E and symmetric
also commutes with P. The field matters for the trace test.
-/

noncomputable section
namespace Bounds558.Trace
open Matrix Finset
open scoped Classical
variable {V : Type} [Fintype V] [DecidableEq V]
  {E X P Q : Matrix V V ℚ}

theorem factor (sym : Eᵀ = E) : ∃ Y : Matrix V V ℚ, E * E * Y = E := by
  let T := Matrix.toLin' E
  have h : IsCompl (LinearMap.range T) (LinearMap.ker T) := by
    apply (Submodule.isCompl_iff_disjoint _ _ (T.finrank_range_add_finrank_ker.ge)).mpr
    rw [Submodule.disjoint_def]
    rintro _ ⟨v,rfl⟩ w
    change E *ᵥ (E *ᵥ v) = 0 at w
    change E *ᵥ v = 0
    apply dotProduct_self_eq_zero.mp
    have a := congrArg (fun u => v ⬝ᵥ u) w
    change v ⬝ᵥ (E *ᵥ (E *ᵥ v)) = v ⬝ᵥ (0 : V → ℚ) at a
    rwa [dotProduct_mulVec,← mulVec_transpose,sym,dotProduct_zero] at a
  have ex (j : V) : ∃ v, (E*E) *ᵥ v = E.col j := by
    have e : Pi.single j (1 : ℚ) ∈ LinearMap.range T ⊔ LinearMap.ker T :=
      h.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨_,⟨v,rfl⟩,w,b,u⟩ := Submodule.mem_sup.mp e
    have f := congrArg T u
    rw [map_add,LinearMap.mem_ker.mp b,add_zero] at f
    change E *ᵥ (E *ᵥ v) = E *ᵥ Pi.single j 1 at f
    rw [mulVec_mulVec,mulVec_single_one] at f
    exact ⟨v,f⟩
  choose F g using ex
  refine ⟨Matrix.of (fun i j => F j i),?_⟩
  ext i j
  exact congrFun (g j) i

structure Projector (E P : Matrix V V ℚ) : Prop where
  through : ∃ Y, P = E*Y
  symmetric : Pᵀ = P
  left : P*E = E
  right : E*P = E
  proj : P*P = P

theorem project (sym : Eᵀ = E) : ∃ P, Projector E P := by
  obtain ⟨Y,c⟩ := factor sym
  let P := E*Y
  have a : E*P = E := by unfold P; rw [← mul_assoc,c]
  have b : Pᵀ*E = E := by
    have z := congrArg Matrix.transpose a
    rwa [transpose_mul,sym] at z
  have d : Pᵀ*P = P := by
    change Pᵀ*(E*Y) = E*Y
    rw [← mul_assoc,b]
  have e : Pᵀ = P := by
    have z := congrArg Matrix.transpose d
    rw [transpose_mul,transpose_transpose,d] at z
    exact z.symm
  rw [e] at b d
  exact ⟨P,⟨Y,rfl⟩,e,b,a,d⟩

theorem Projector.vanish (p : Projector E P) (g : X*E = 0) : X*P = 0 := by
  obtain ⟨Y,u⟩ := p.through
  rw [u,← mul_assoc,g,zero_mul]

omit [DecidableEq V] in
theorem Projector.comm (p : Projector E P) (sym : Xᵀ = X) (c : X*E = E*X) :
    X*P = P*X := by
  obtain ⟨Y,u⟩ := p.through
  have g : P*(X*P) = X*P := by
    calc
      _ = P*((X*E)*Y) := by rw [mul_assoc X,u]
      _ = E*(X*Y) := by rw [c,mul_assoc E,← mul_assoc P,p.left]
      _ = _ := by rw [← mul_assoc,← c,mul_assoc,← u]
  have z := congrArg Matrix.transpose g
  rw [transpose_mul,transpose_mul,p.symmetric,sym,mul_assoc,g] at z
  exact z

#print axioms project
#print axioms Projector.comm
end Bounds558.Trace
