import ErdosGraph3.CubeWeightsLift

/-!
# Reordering the weights

Swapping two consecutive coordinates also multiplies the
function by the sign of the product of the two bits. This
accounts for the sign convention in the operator.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

def sw (x : Word) := push (rest x 0) (push (x 0) (rest (rest x)))
def correction (x : Word) := unit (x 0 && rest x 0)

theorem swap (a b : ℕ) (w : List ℕ) : Refines (b::a::w) (a::b::w) := by
  refine ⟨by simp; ring,by simp [and_left_comm],correction,sw,fun _ => unit_sign _,fun f x => ?_⟩
  obtain ⟨i,y,rfl⟩ := decompose x
  obtain ⟨j,z,rfl⟩ := decompose y
  simp only [op_push,liftBy,sw,correction,rest_push,first_push]
  rw [op_scale]
  cases i <;> cases j <;> norm_num [unit] <;> ring

theorem permute (h : List.Perm w v) : Refines w v := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact ih.cons a
  | swap a b w => exact swap a b w
  | trans _ _ p q => exact p.trans q

theorem Refines.append (p : Refines w v) (z : List ℕ) : Refines (w++z) (v++z) :=
  (permute List.perm_append_comm).trans ((p.prepend z).trans (permute List.perm_append_comm))

theorem bring (ha : a ∈ w) : Refines w (a::w.erase a) := permute (List.perm_cons_erase ha)

theorem bring_two (ha : a ∈ w) (hb : b ∈ w) (ne : a ≠ b) :
    ∃ z, Refines w (a::b::z) ∧ z.length+2 = w.length ∧
      List.Perm w (a::b::z) := by
  have u := List.perm_cons_erase ha
  have v := u.mem_iff.mp hb
  have h : b ∈ w.erase a := (List.mem_cons.mp v).resolve_left ne.symm
  have g := u.trans ((List.perm_cons_erase h).cons a)
  exact ⟨_,permute g,by simpa [List.length_cons] using g.length_eq.symm,g⟩

end Weights

#print axioms Weights.swap
#print axioms Weights.permute
#print axioms Weights.Refines.append
#print axioms Weights.bring_two
end Bounds86
