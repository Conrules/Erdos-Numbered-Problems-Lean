import ErdosGraph3.CubeSigningSpin

/-!
# A finite rule with odd squares

Use the positive edges and set all trailing bits to zero.
Each clause on the local field is now a statement about
the signed degree on a finite cube.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Signing

open Bounds86.Weights Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {x : Finset (Fin n)} {f : Word → ℤ}
  {g : Rules (Fin n)} {H : Graph n}

def tailZero (x : Finset (Fin n)) : Word := fun i =>
  if e : i < n then decide (⟨i,e⟩ ∈ x) else false

theorem bit (x : Finset (Fin n)) (i : Fin n) : tailZero x i = decide (i ∈ x) := by
  simp only [tailZero,dif_pos i.isLt]

theorem bit_toggle (x : Finset (Fin n)) (i : Fin n) :
    tailZero (toggle i x) = flip i (tailZero x) := by
  funext j
  by_cases h : j < n
  · let t : Fin n := ⟨j,h⟩
    change tailZero (toggle i x) t = flip i (tailZero x) t
    by_cases u : t = i
    · rw [u,flip,if_pos rfl,bit,bit]
      simp
    rw [flip,if_neg (show t.val ≠ i.val from fun h => u (Fin.ext h)),bit,bit]
    simp only [toggle_other u]
  simp only [flip,if_neg (show j ≠ i.val from by omega),tailZero,dif_neg h]

def rule (n : ℕ) (f : Word → ℤ) : Rules (Fin n) :=
  fun i x => if spin f i (tailZero x) = 1 then 1 else 0

def OddFaces (g : Rules (Fin n)) :=
  ∀ (i j : Fin n), i ≠ j → ∀ x,
    sign (g i x) * sign (g i (toggle j x)) * sign (g j x) * sign (g j (toggle i x)) = -1

def Short (r : ℕ) (g : Rules (Fin n)) :=
  ∀ x, height g x = (r:ℝ)-1 ∨ height g x = (r:ℝ)+1

theorem blind (n : ℕ) (f : Word → ℤ) : Blind univ (rule n f) := by
  intro i _ x
  by_cases h : i ∈ x
  · rw [insert_eq_of_mem h]
  rw [← show toggle i x = insert i x from if_neg h,rule,rule,bit_toggle,spin_axis]

theorem rule_sign (p : ∀ x, IsSign (f x)) (i : Fin n) (x : Finset (Fin n)) :
    sign (rule n f i x) = (spin f i (tailZero x) : ℝ) := by
  rcases spin_sign p i (tailZero x) with h|h <;> norm_num [rule,h,sign]

theorem odd_faces (p : ∀ x, IsSign (f x)) (n : ℕ) : OddFaces (rule n f) := by
  intro i j h x
  simp only [rule_sign p,bit_toggle]
  exact_mod_cast spin_face p (show i.val ≠ j.val from fun e => h (Fin.ext e)) (tailZero x)

theorem realize_field (g : Field (List.replicate n 1) (Band r)) :
    ∃ w : Rules (Fin n), Blind univ w ∧ OddFaces w ∧ Short r w := by
  obtain ⟨f,p,t⟩ := g
  refine ⟨rule n f,blind _ _,odd_faces p _,fun x => ?_⟩
  simp only [height,rule_sign p,← Int.cast_sum,spin_sum]
  exact_mod_cast t (tailZero x)

end Signing

#print axioms Signing.bit_toggle
#print axioms Signing.blind
#print axioms Signing.odd_faces
#print axioms Signing.realize_field
end Bounds86
