import ErdosGraph3.StarLower
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.LinearCombination

/-!
# A finite-field construction with additional vertices

In characteristic two join (a,b) to (c,d) if b+d = ac,
with a and c nonzero. An additional vertex for a column
is joined to all points in that column. These are affine
coordinates for a polarity construction. Compare Kawane,
Zenodo 24952193, and Alcántara, section 7 of
https://github.com/juanfran/erdos-552-cycle-star/blob/1875435/PROOF.md.
-/

noncomputable section
namespace Bounds552.Columns
open SimpleGraph
open scoped Classical

variable {K : Type} [Field K] [CharP K 2] {l : ℕ}

abbrev Point (K : Type) [Field K] := Kˣ × K
abbrev Vertex (K : Type) [Field K] (l : ℕ) := Point K ⊕ Fin l

def line (x y : Point K) : Prop := x.2 + y.2 = (x.1 : K) * (y.1 : K)

def rel (f : Fin l ↪ Kˣ) : Vertex K l → Vertex K l → Prop
  | .inl x, .inl y => line x y
  | .inl x, .inr i => x.1 = f i
  | .inr i, .inl x => x.1 = f i
  | .inr _, .inr _ => False

omit [CharP K 2] in
theorem flip {x y : Point K} (h : line x y) : line y x := by
  rw [line,add_comm,mul_comm]
  exact h

def graph (f : Fin l ↪ Kˣ) : SimpleGraph (Vertex K l) where
  Adj := rel f
  symm := by
    constructor
    rintro (x|x) (y|y) h
    · exact flip h
    all_goals exact h
  loopless := by
    constructor
    rintro (x|i) h
    · change x.2 + x.2 = (x.1 : K)*(x.1 : K) at h
      rw [CharTwo.add_self_eq_zero] at h
      exact (mul_ne_zero x.1.ne_zero x.1.ne_zero) h.symm
    · exact h

variable {x y a b : Point K} {f : Fin l ↪ Kˣ}

omit [CharP K 2] in
theorem same_column (e : a.1 = b.1) (h : line x a) (k : line x b) : a = b := by
  unfold line at h k
  rw [e] at h
  exact Prod.ext e (add_left_cancel (h.trans k.symm))

omit [CharP K 2] in
theorem unique (ne : x ≠ y) (xa : line x a) (ya : line y a)
    (xb : line x b) (yb : line y b) : a = b := by
  have u : (x.1 : K) ≠ (y.1 : K) := fun h =>
    ne (same_column (Units.ext h) (flip xa) (flip ya))
  refine same_column (Units.ext (mul_left_cancel₀ (sub_ne_zero.mpr u) ?_)) xa xb
  unfold line at *
  linear_combination -xa + ya + xb - yb

theorem thin (f : Fin l ↪ Kˣ) : Thin (graph f) := by
  rintro (x|x) (y|y) (a|a) (b|b) ne xa ya xb yb
  all_goals simp only [graph,rel,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at *
  all_goals first
    | contradiction
    | exact unique ne xa ya xb yb
    | exact f.injective (xa.symm.trans xb)
    | exact same_column (xa.trans xb.symm) ya yb
    | exact same_column (ya.trans yb.symm) xa xb
    | exact (ne (f.injective (xa.symm.trans ya))).elim
    | exact (ne (same_column (xb.trans yb.symm) (flip xa) (flip ya))).elim
    | exact (ne (same_column (xa.trans ya.symm) (flip xb) (flip yb))).elim

#print axioms thin
end Bounds552.Columns
