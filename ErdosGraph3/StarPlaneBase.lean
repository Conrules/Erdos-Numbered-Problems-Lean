import ErdosGraph3.StarConstruction

/-!
# A flexible polarity construction for the four-cycle versus a star

Use all affine columns over an arbitrary field, with one pole
for each column. Delete loops explicitly. We will keep some
whole columns with their poles and add arbitrary affine points
until the desired order is reached.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

variable {K : Type} [Field K] {n m k q d N : ℕ}

abbrev Point (K : Type) := K × K
abbrev Vertex (K : Type) := Point K ⊕ K

def line (x y : Point K) : Prop := x.2 + y.2 = x.1*y.1

def relation : Vertex K → Vertex K → Prop
  | .inl x, .inl y => line x y
  | .inl x, .inr u => x.1 = u
  | .inr u, .inl x => x.1 = u
  | .inr _, .inr _ => False

variable {x y a b : Point K}

lemma flip (h : line x y) : line y x := by
  rwa [line,add_comm,mul_comm]

def graph (K : Type) [Field K] : SimpleGraph (Vertex K) where
  Adj x y := x ≠ y ∧ relation x y
  symm := by
    constructor
    rintro x y ⟨e,h⟩
    refine ⟨e.symm,?_⟩
    cases x <;> cases y
    · exact flip h
    all_goals exact h
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma same (e : a.1 = b.1) (i : line x a) (j : line x b) : a = b := by
  unfold line at i j
  rw [e] at i
  exact Prod.ext e (add_left_cancel (i.trans j.symm))

lemma unique (ne : x ≠ y) (xa : line x a) (ya : line y a) (xb : line x b) (yb : line y b) :
    a = b := by
  have u : x.1 ≠ y.1 := fun h => ne (same h (flip xa) (flip ya))
  refine same (mul_left_cancel₀ (sub_ne_zero.mpr u) ?_) xa xb
  unfold line at *
  linear_combination -xa + ya + xb - yb

theorem thin (K : Type) [Field K] : Thin (graph K) := by
  rintro (x|x) (y|y) (a|a) (b|b) ne ⟨_,xa⟩ ⟨_,ya⟩ ⟨_,xb⟩ ⟨_,yb⟩
  all_goals simp only [relation,ne_eq,Sum.inl.injEq,Sum.inr.injEq] at *
  all_goals first
    | contradiction
    | exact unique ne xa ya xb yb
    | exact xa.symm.trans xb
    | exact same (xa.trans xb.symm) ya yb
    | exact same (ya.trans yb.symm) xa xb
    | exact (ne (xa.symm.trans ya)).elim
    | exact (ne (same (xb.trans yb.symm) (flip xa) (flip ya))).elim
    | exact (ne (same (xa.trans ya.symm) (flip xb) (flip yb))).elim
#print axioms unique
#print axioms thin
end Bounds552.Plane
