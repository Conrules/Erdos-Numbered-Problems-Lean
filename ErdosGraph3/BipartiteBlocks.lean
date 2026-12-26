import ErdosGraph3.BipartiteFibres

/-!
# A symmetric finite-field table with two occurrences per difference

Put D = a^2-4, a nonsquare, with a nonzero. For the two
blocks of rows we use the following symmetric quadratic
array. Differences within a row block are affine with
nonzero slope in each column block. Differences between
the blocks reduce to a square and D times a square, with
the same additive constant after completing the squares.

This is a symmetric generalized Hadamard construction of
type GH(q,2). Generalized Hadamard matrices of these sizes
are classical. Here symmetry lets a single table define
an undirected complete-graph colouring.
-/

noncomputable section
namespace Bounds558
variable {K : Type} [Field K] {a : K}

def block (a : K) : K ⊕ K → K ⊕ K → K
  | .inl x, .inl z => x^2 + a*x*z + z^2
  | .inl x, .inr z => (a^2-4)*(x*z+z^2)
  | .inr x, .inl z => (a^2-4)*(x*z+x^2)
  | .inr x, .inr z => (a^2-4)*a*x*z

theorem symmetric (a : K) (x y) : block a x y = block a y x := by
  cases x <;> cases y <;> simp only [block] <;> ring

theorem linear_left (h : Good a) {x y : K} (ne : x ≠ y) :
    Twice (fun w => block a (.inl x) w - block a (.inl y) w) := by
  apply two_sides
  · intro u v e
    simp only [block] at e
    apply sub_eq_zero.mp
    apply (mul_left_cancel₀ (mul_ne_zero h.1 (sub_ne_zero.mpr ne)))
    rw [mul_zero]
    linear_combination e
  · intro u v e
    simp only [block] at e
    apply sub_eq_zero.mp
    apply (mul_left_cancel₀ (mul_ne_zero h.nonzero (sub_ne_zero.mpr ne)))
    rw [mul_zero]
    linear_combination e

theorem linear_right (h : Good a) {x y : K} (ne : x ≠ y) :
    Twice (fun w => block a (.inr x) w - block a (.inr y) w) := by
  apply two_sides
  · intro u v e
    simp only [block] at e
    apply sub_eq_zero.mp
    apply (mul_left_cancel₀ (mul_ne_zero h.nonzero (sub_ne_zero.mpr ne)))
    rw [mul_zero]
    linear_combination e
  · intro u v e
    simp only [block] at e
    apply sub_eq_zero.mp
    apply (mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h.nonzero h.1) (sub_ne_zero.mpr ne)))
    rw [mul_zero]
    linear_combination e

def coordinates (a x y : K) : K ⊕ K → K ⊕ K
  | .inl z => .inl (2*z + (a*x - (a^2-4)*y))
  | .inr z => .inr (2*z + (x - a*y))

theorem coordinate_inj (two : (2:K) ≠ 0) (a x y : K) :
    Function.Injective (coordinates a x y) := by
  rintro (u|u) (v|v) e <;> simp only [coordinates,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at *
  · exact mul_left_cancel₀ two (add_right_cancel e)
  · exact mul_left_cancel₀ two (add_right_cancel e)

theorem complete_square (a x y : K) (w : K ⊕ K) :
    folded (a^2-4) (coordinates a x y w) =
      4*(block a (.inl x) w - block a (.inr y) w) + (a^2-4)*(x-a*y)^2 := by
  cases w <;> simp only [coordinates,folded,Sum.elim_inl,Sum.elim_inr,block] <;> ring

theorem between (h : Good a) (two : (2:K) ≠ 0) (x y : K) :
    Twice (fun w => block a (.inl x) w - block a (.inr y) w) := by
  apply (folded_twice h.2).pull (coordinates a x y) (coordinate_inj two _ _ _)
  intro u v e
  rw [complete_square,complete_square,e]

theorem all_pairs (h : Good a) (two : (2:K) ≠ 0) {x y : K ⊕ K} (ne : x ≠ y) :
    Twice (fun w => block a x w - block a y w) := by
  rcases x with x|x <;> rcases y with y|y
  · exact linear_left h (fun e => ne (congrArg Sum.inl e))
  · exact between h two x y
  · intro u v w e f
    apply between h two y x u v w
    · simpa only [neg_sub] using congrArg Neg.neg e
    · simpa only [neg_sub] using congrArg Neg.neg f
  · exact linear_right h (fun e => ne (congrArg Sum.inr e))

theorem block_table [Fintype K] [DecidableEq K] (h : Good a) (two : (2:K) ≠ 0) :
    Table (block a) 2 := ⟨symmetric a,fun _ _ ne => (all_pairs h two ne).card⟩

#print axioms complete_square
#print axioms block_table
end Bounds558
