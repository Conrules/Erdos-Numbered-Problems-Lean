import ErdosGraph3.BipartiteSupports
import Mathlib.Data.Rat.Lemmas

/-!
# A rational invariant line

The sum v of the two rows joined by a +1 is a 6-eigenvector
of E. Its eigenspace is one-dimensional. The rational matrix B
preserves this line, yet B² acts on it as multiplication by 3.
-/

noncomputable section
namespace Bounds558.Thirteen
open Matrix Finset
open scoped Classical
open Trace (Projector J)

variable {V H : Type} [Fintype V] [Fintype H] [DecidableEq V]
  {E P B : Matrix V V ℚ} {Y : Matrix H V ℚ}
  {i j k z : V}

namespace Panel
variable (g : Panel B E Y)
include g

theorem positive : ∃ i j, E i j = 1 := by
  by_contra! h
  apply g.nontrivial
  ext i j
  have w (k : V) (_ : k ∈ univ) : E i k ≤ 0 := by
    by_cases a : E i k = 0
    · exact a.le
    have f := (g.sign a).resolve_left (h i k)
    linarith only [f]
  exact (sum_eq_zero_iff_of_nonpos w).mp (g.zero i) j (mem_univ _)

theorem vector_formula (h : E i j = 1) (v : V → ℚ) (k : V) :
    (E *ᵥ v) k = E i k * (E *ᵥ v) j + E j k * (E *ᵥ v) i := by
  have e : E i j ≠ 0 := by rw [h]; decide
  simp only [mulVec,dotProduct,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have c := g.two_row e k z
  rw [h,one_mul] at c
  rw [c,add_mul,mul_assoc,mul_assoc]

theorem vector_entry (e : E i j ≠ 0) (a b : ℚ) :
    (E *ᵥ (fun z => E i z * a + E j z * b)) i = 6*a := by
  have h (k : V) (_ : k ∈ univ) :
      E i k * (E i k * a + E j k * b) = E i k ^ 2 * a := by
    rw [mul_add,← mul_assoc,← mul_assoc,g.disjoint e,zero_mul,add_zero,sq]
  simp only [mulVec,dotProduct]
  rw [sum_congr rfl h,← Finset.sum_mul,g.six e]

theorem invariant (h : E i j = 1) :
    E *ᵥ (fun z => E i z + E j z) = (6:ℚ) • (fun z => E i z + E j z) := by
  have f (x y : V) (a : E x y = 1) :
      (E *ᵥ (fun z => E x z + E y z)) x = 6 := by
    simpa using g.vector_entry (show E x y ≠ 0 by rw [a]; decide) 1 1
  have b : (E *ᵥ (fun z => E i z + E j z)) j = 6 := by
    simpa only [add_comm] using f j i ((g.swap i j).trans h)
  funext k
  rw [g.vector_formula h,b,f i j h,Pi.smul_apply,smul_eq_mul]
  ring

theorem unique_line (h : E i j = 1) {v : V → ℚ}
    (e : E *ᵥ v = (6:ℚ) • v) : v = v i • (fun z => E i z + E j z) := by
  have f (k : V) : v k = E i k * v j + E j k * v i := by
    have d := g.vector_formula h v k
    rw [e,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
      smul_eq_mul] at d
    linarith only [d]
  have z := g.vector_entry (show E i j ≠ 0 by rw [h]; decide) (v j) (v i)
  rw [← funext f,e,Pi.smul_apply,smul_eq_mul] at z
  have y : v j = v i := by linarith only [z]
  funext k
  rw [Pi.smul_apply,smul_eq_mul,f k,y]
  ring

theorem impossible : False := by
  obtain ⟨i,j,h⟩ := g.positive
  let v : V → ℚ := fun z => E i z + E j z
  have a : v i = 1 := by unfold v; rw [g.hollow,g.swap i j,h,zero_add]
  have e : E *ᵥ v = (6:ℚ) • v := g.invariant h
  have f : E *ᵥ (B *ᵥ v) = (6:ℚ) • (B *ᵥ v) := by
    rw [mulVec_mulVec,← g.comm,← mulVec_mulVec,e,mulVec_smul]
  let q := (B *ᵥ v) i
  have u : B *ᵥ v = q • v := g.unique_line h f
  have w := congrArg (fun A : Matrix V V ℚ => A *ᵥ v) g.action
  change (_ + _) *ᵥ v = (_ • E) *ᵥ v at w
  rw [add_mulVec,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec v E E,e,mulVec_smul,
    mulVec_smul,e,← mulVec_mulVec,u,mulVec_smul,u] at w
  have k := congrFun w i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,a] at k
  have sq : IsSquare ((3:ℕ):ℚ) := ⟨q,by norm_num; linarith only [k]⟩
  have n : ¬ IsSquare (3:ℕ) := by
    rintro ⟨x,r⟩
    rcases le_or_gt x 1 with t|t <;> nlinarith
  exact n (Rat.isSquare_natCast_iff.mp sq)

end Panel
#print axioms Panel.impossible
end Bounds558.Thirteen
