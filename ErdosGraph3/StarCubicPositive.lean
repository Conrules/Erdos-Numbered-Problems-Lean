import ErdosGraph3.StarCubicNewton

/-!
# The matrix iteration is entrywise nonnegative

Keep the action on a common orthonormal basis and on
the constant direction. Positivity here is entrywise.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift
open Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {U D B : Matrix V V ℝ}
  {g f : V → ℝ}

structure Realizes (U : Matrix V V ℝ) (g : V → ℝ) (b : ℝ → ℝ) (X : Matrix V V ℝ) : Prop where
  acts : Acts X U (fun i => b (g i))
  const : J V * X = b 3 • J V
  nn : ∀ i j, 0 ≤ X i j

variable {b c : ℝ → ℝ} {X Y : Matrix V V ℝ}

lemma scalar (U : Matrix V V ℝ) (g : V → ℝ) {k : ℝ} (h : 0 ≤ k) :
    Realizes U g (fun _ => k) (k • 1) := by
  constructor
  · intro i
    rw [smul_mulVec,one_mulVec]
  · rw [Matrix.mul_smul,Matrix.mul_one]
  intro i j
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split <;> simp [h]

omit [DecidableEq V] in
lemma Realizes.plus (p : Realizes U g b X) (q : Realizes U g c Y) :
    Realizes U g (fun z => b z + c z) (X+Y) := by
  constructor
  · intro i
    rw [add_mulVec,p.acts i,q.acts i,add_smul]
  · rw [Matrix.mul_add,p.const,q.const,add_smul]
  exact fun i j => add_nonneg (p.nn i j) (q.nn i j)

omit [DecidableEq V] in
lemma Realizes.times (p : Realizes U g b X) (q : Realizes U g c Y) :
    Realizes U g (fun z => b z * c z) (X*Y) := by
  refine ⟨p.acts.mul q.acts,?_,?_⟩
  · rw [← Matrix.mul_assoc,p.const,Matrix.smul_mul,q.const,smul_smul]
  intro i j
  exact sum_nonneg fun k _ => mul_nonneg (p.nn i k) (q.nn k j)

omit [DecidableEq V] in
lemma Realizes.scale (p : Realizes U g b X) {k : ℝ} (h : 0 ≤ k) :
    Realizes U g (fun z => b z / k) (k⁻¹ • X) := by
  constructor
  · intro i
    rw [smul_mulVec,p.acts i,smul_smul]
    change (k⁻¹ * b (g i)) • U.col i = (b (g i) / k) • U.col i
    rw [div_eq_mul_inv,mul_comm k⁻¹]
  · rw [Matrix.mul_smul,p.const,smul_smul,div_eq_mul_inv,mul_comm k⁻¹]
  exact fun i j => mul_nonneg (inv_nonneg.mpr h) (p.nn i j)

def Eₙ (D : Matrix V V ℝ) : ℕ → Matrix V V ℝ
  | 0 => (25:ℝ)⁻¹ • ((6:ℝ) • 1+D)
  | n+1 => (4:ℝ)⁻¹ • (Eₙ D n * Eₙ D n * ((3:ℝ) • 1+Eₙ D n))

def Pₙ (D : Matrix V V ℝ) : ℕ → Matrix V V ℝ
  | 0 => (1/5:ℝ) • 1
  | n+1 => Pₙ D n * ((1:ℝ) • 1+(2:ℝ)⁻¹ • Eₙ D n)

theorem realize (p : Realizes U g (fun z => z) D) (n : ℕ) :
    Realizes U g (fun z => err z n) (Eₙ D n) ∧
    Realizes U g (fun z => step z n) (Pₙ D n) := by
  induction n with
  | zero =>
    exact ⟨((scalar U g (by norm_num : (0:ℝ) ≤ 6)).plus p).scale (k := 25) (by norm_num),
      scalar U g (by norm_num : (0:ℝ) ≤ 1/5)⟩
  | succ n ih =>
    obtain ⟨r,s⟩ := ih
    exact ⟨((r.times r).times ((scalar U g (by norm_num : (0:ℝ) ≤ 3)).plus r)).scale
      (k := 4) (by norm_num),s.times ((scalar U g (by norm_num : (0:ℝ) ≤ 1)).plus
        (r.scale (k := 2) (by norm_num)))⟩
end Lift
#print axioms Lift.realize
end Bounds552.Cubic
