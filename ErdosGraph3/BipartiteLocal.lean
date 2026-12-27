import ErdosGraph3.BipartitePanel

/-!
# A polynomial identity retaining each diagonal entry

Let Q=I−P, where P projects onto the image of E, and write
F=(B²−I)²+7B². Right multiplication by Q removes E from
the Gram matrix. The cancelling polynomial identity is

    (9−x²)((x²−1)²+7x²) + (x³−2x)² = 9+48x².

All entries of the first two rectangular matrices remain integral.
-/

noncomputable section
namespace Bounds558.Thirteen
open Matrix Finset
open scoped Classical
open Trace (Projector J)

variable {V H : Type} [Fintype V] [Fintype H] [DecidableEq V]
  {E P B : Matrix V V ℚ} {Y : Matrix H V ℚ}
  {i j k z : V}

def quad (B : Matrix V V ℚ) := B*B - 1
def cubic (B : Matrix V V ℚ) := B*B*B - (2:ℚ) • B
def poly (B : Matrix V V ℚ) := quad B * quad B + (7:ℚ) • (B*B)

theorem expand (B : Matrix V V ℚ) :
    cubic B * cubic B + (((9:ℚ) • (1 : Matrix V V ℚ)) - B*B)*poly B =
      (9:ℚ) • (1 : Matrix V V ℚ) + (48:ℚ) • (B*B) := by
  ext i j
  simp only [cubic,poly,quad,mul_add,sub_mul,mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,mul_assoc,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

namespace Panel
variable (g : Panel B E Y)
include g

theorem jb : J V * B = (4:ℚ) • J V := by
  ext i j
  simp [Matrix.mul_apply,g.bcol]

theorem jpoly : J V * poly B = (337:ℚ) • J V := by
  ext i j
  simp only [poly,quad,mul_add,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one,← mul_assoc,g.jb,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul]
  ring

theorem jb3 : J V * cubic B = (56:ℚ) • J V := by
  ext i j
  simp only [cubic,mul_sub,Matrix.smul_mul,Matrix.mul_smul,← mul_assoc,g.jb,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem commute_gram : B * (Yᵀ * Y) = (Yᵀ * Y) * B := by
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq g.gram),mul_sub,sub_mul,mul_sub,sub_mul,
    mul_add,add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    mul_one,one_mul,g.jb,g.bj,g.comm,mul_assoc]

theorem gram_poly :
    (Y*quad B)ᵀ * (Y*quad B) + (7:ℚ) • ((Y*B)ᵀ * (Y*B)) = Yᵀ * Y * poly B := by
  have h : quad B * (Yᵀ*Y) = Yᵀ*Y*quad B := by
    rw [quad,sub_mul,mul_sub,one_mul,mul_one,mul_assoc B B,g.commute_gram,← mul_assoc,
      g.commute_gram,mul_assoc]
  have u : (quad B)ᵀ = quad B := by rw [quad,transpose_sub,transpose_mul,g.bs,transpose_one]
  have f (A : Matrix V V ℚ) (sa : Aᵀ = A) (ca : A*(Yᵀ*Y) = Yᵀ*Y*A) :
      (Y*A)ᵀ * (Y*A) = Yᵀ*Y*(A*A) := by
    rw [transpose_mul,sa,← Matrix.mul_assoc,Matrix.mul_assoc A Yᵀ Y,ca,mul_assoc]
  rw [f _ u h,f _ g.bs g.commute_gram,poly,mul_add,Matrix.mul_smul]

theorem projection_comm (p : Projector E P) : B*P = P*B := p.comm g.bs g.comm

theorem column_identity (p : Projector E P) :
    (Y*quad B)ᵀ * (Y*quad B) + (7:ℚ) • ((Y*B)ᵀ * (Y*B)) +
      (cubic B * (1-P))ᵀ * (cubic B * (1-P)) =
      ((9:ℚ) • (1 : Matrix V V ℚ) + (48:ℚ) • (B*B) +
      (1011:ℚ) • J V) * (1-P) := by
  let Q := 1-P
  have q : Q*Q = Q := by unfold Q; rw [sub_mul,one_mul,mul_sub,mul_one,p.proj,sub_self,sub_zero]
  have s : Qᵀ = Q := by unfold Q; rw [transpose_sub,transpose_one,p.symmetric]
  have c : B*Q = Q*B := by unfold Q; rw [mul_sub,sub_mul,mul_one,one_mul,g.projection_comm p]
  have cp : cubic B * Q = Q * cubic B := by
    rw [cubic,sub_mul,mul_sub Q,Matrix.smul_mul,Matrix.mul_smul,mul_assoc (B*B),c,
      ← mul_assoc (B*B),mul_assoc B B Q,c,← mul_assoc B Q B,c,mul_assoc Q B B,mul_assoc Q (B*B)]
  have cs : (cubic B)ᵀ = cubic B := by
    rw [cubic,transpose_sub,transpose_mul,transpose_mul,transpose_smul,g.bs,mul_assoc]
  have ep : E*Q = 0 := by unfold Q; rw [mul_sub,mul_one,p.right,sub_self]
  have b : B*B*Q = Q*(B*B) := by
    rw [mul_assoc,c,← mul_assoc,c,mul_assoc]
  have r : quad B * Q = Q * quad B := by rw [quad,sub_mul,mul_sub Q,b,one_mul,mul_one]
  have a : poly B * Q = Q * poly B := by
    rw [poly,add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,b,mul_assoc,r,← mul_assoc,r,mul_assoc]
  have yp : Y*P = 0 := by
    obtain ⟨D,u⟩ := p.through
    rw [u,← Matrix.mul_assoc,g.kernel,Matrix.zero_mul]
  have yq : Yᵀ * Y * Q = Yᵀ * Y := by
    unfold Q
    rw [mul_sub,mul_one,Matrix.mul_assoc Yᵀ Y P,yp,Matrix.mul_zero,sub_zero]
  have x : Yᵀ*Y*poly B + cubic B * cubic B =
      (9:ℚ) • (1 : Matrix V V ℚ) + (48:ℚ) • (B*B) +
        (1011:ℚ) • J V - E*poly B := by
    have e : Yᵀ*Y = ((9:ℚ) • (1 : Matrix V V ℚ) - B*B) + (3:ℚ) • J V - E := by
      rw [eq_sub_of_add_eq (eq_sub_of_add_eq g.gram)]
      abel
    rw [e,sub_mul,add_mul,Matrix.smul_mul,g.jpoly,smul_smul,
      show (3:ℚ)*337=1011 by norm_num,← expand]
    abel
  have v := congrArg (fun A : Matrix V V ℚ => A * Q) x
  simp only [add_mul,sub_mul,mul_assoc E (poly B),a,← mul_assoc E Q,ep,zero_mul,sub_zero,
    mul_assoc (Yᵀ*Y) (poly B),← mul_assoc (Yᵀ*Y) Q,yq] at v
  rw [g.gram_poly]
  change _ + (cubic B * Q)ᵀ * (cubic B * Q) = _ * Q
  rw [transpose_mul,cs,s,← cp,mul_assoc (cubic B) Q,← mul_assoc Q,
    ← cp,mul_assoc (cubic B) Q,q,← mul_assoc,add_mul,add_mul]
  exact v

end Panel
#print axioms Panel.column_identity
end Bounds558.Thirteen
