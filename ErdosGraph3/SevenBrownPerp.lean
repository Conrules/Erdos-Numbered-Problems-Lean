import ErdosGraph3.SevenRowsTransfer
import Mathlib.Tactic.FieldSimp

/-!
# Orthogonality in three field coordinates

The common orthogonal subspace of two independent vectors
is a line. We give an elementary proof by cross products so
that all calculations also apply over small finite fields.
-/

noncomputable section
namespace Bounds766.Brown
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

variable {F : Type*} [Field F] {d t : F} {a b c x y z u v w : F × F × F}

def inner3 (x y : F × F × F) := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def wedge (x y : F × F × F) :=
  (x.2.1*y.2.2-x.2.2*y.2.1, x.2.2*y.1-x.1*y.2.2, x.1*y.2.1-x.2.1*y.1)

def Independent (x y : F × F × F) := x ≠ 0 ∧ ∀ t : F, y ≠ t • x

lemma parallel_of_wedge (p : x ≠ 0) (h : wedge x y = 0) :
    ∃ t : F, y = t • x := by
  simp only [wedge,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h
  obtain ⟨a,b,c⟩ := h
  by_cases e : x.1 = 0
  · by_cases f : x.2.1 = 0
    · have g : x.2.2 ≠ 0 := by
        intro t
        exact p (Prod.ext e (Prod.ext f t))
      refine ⟨y.2.2/x.2.2,?_⟩
      simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
      field_simp
      exact ⟨by linear_combination b, by linear_combination -a,trivial⟩
    refine ⟨y.2.1/x.2.1,?_⟩
    simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    field_simp
    exact ⟨by linear_combination -c,trivial,by linear_combination a⟩
  refine ⟨y.1/x.1,?_⟩
  simp only [Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  field_simp
  exact ⟨trivial,by linear_combination c,by linear_combination -b⟩

lemma independent_wedge (h : Independent x y) : wedge x y ≠ 0 := by
  intro e
  obtain ⟨t,g⟩ := parallel_of_wedge h.1 e
  exact h.2 t g

lemma orthogonal (h : inner3 x u = 0) (k : inner3 y u = 0) :
    wedge (wedge x y) u = 0 := by
  unfold inner3 at h k
  simp only [wedge,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  exact ⟨by linear_combination y.1*h - x.1*k,
    by linear_combination y.2.1*h - x.2.1*k,by linear_combination y.2.2*h - x.2.2*k⟩

theorem not_two_planes (xy : Independent x y) (uv : Independent u v)
    (xu : inner3 x u = 0) (yu : inner3 y u = 0)
    (xv : inner3 x v = 0) (yv : inner3 y v = 0) : False := by
  have ne := independent_wedge xy
  obtain ⟨t,rfl⟩ := parallel_of_wedge ne (orthogonal xu yu)
  obtain ⟨s,rfl⟩ := parallel_of_wedge ne (orthogonal xv yv)
  exact independent_wedge uv (by
    simp only [wedge,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    exact ⟨by ring,by ring,by ring⟩)

#print axioms parallel_of_wedge
#print axioms orthogonal
#print axioms not_two_planes
end Bounds766.Brown
