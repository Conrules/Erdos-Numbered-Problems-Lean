import ErdosGraph3.TwelveSelect
import ErdosGraph3.TwelveProduct

/-!
# Counting labelled copies

A labelling consists of four row vertices and three column vertices.
Injectivity of the edge-colour map forces distinct vertices on each
side. The non-loop condition ensures disjointness across the sides.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} {c : V → V → I} {U : I → Finset V}
variable {d : ℕ}

abbrev Lab (V : Type*) := (R → V) × (J → V)

def paint (c : V → V → I) (z : Lab V) (p : R × J) := c (z.1 p.1) (z.2 p.2)

structure Rainbow (c : V → V → I) (z : Lab V) : Prop where
  off : ∀ i j, z.1 i ≠ z.2 j
  distinct : Function.Injective (paint c z)

theorem Rainbow.rows {z : Lab V} (h : Rainbow c z) : Function.Injective z.1 := by
  intro i j he
  have a : (i,(0:J)) = (j,0) := h.distinct (by simp [paint,he])
  exact congrArg Prod.fst a

theorem Rainbow.cols {z : Lab V} (h : Rainbow c z) : Function.Injective z.2 := by
  intro i j he
  have a : ((0:R),i) = (0,j) := h.distinct (by simp [paint,he])
  exact congrArg Prod.snd a

def Within (A : Finset V) (z : Lab V) :=
  (∀ i, z.1 i ∈ A) ∧ ∀ j, z.2 j ∈ A

variable [Fintype V]

def copies (c : V → V → I) (A : Finset V) : Finset (Lab V) :=
  {z : Lab V | Rainbow c z ∧ Within A z}

@[simp] theorem in_copies {A : Finset V} {z : Lab V} :
    z ∈ copies c A ↔ Rainbow c z ∧ Within A z := by simp only [copies,mem_filter,mem_univ,true_and]

def labelled (c : V → V → I) : ℕ := #(copies c univ)

def make (x : V) (y r : J → V) : Lab V := (join x r,y)

omit [Fintype V] in
theorem make_inj (x : V) (y : J → V) : Function.Injective (make x y) :=
  fun _ _ e => join_inj (congrArg Prod.fst e)

variable {x : V} {y r : J → V} {u v g : J → I}

theorem realize (hc : Balanced c d) (h : Full g u v)
    (ht : ∀ j, x ≠ y j ∧ c x (y j) = g j)
    (hr : ∀ i, r i ∈ common c U y v (u i)) : Rainbow c (make x y r) := by
  have hh (i j : J) := (mem_filter.mp (hr i)).2 j
  have e : paint c (make x y r) = board g u v := by
    funext ⟨i,j⟩
    induction i using Fin.cases with
    | zero => exact (ht j).2
    | succ i =>
      rw [rest]
      change c (join x r i.succ) (y j) = _
      rw [join_succ,hc.symm,(hh i j).2,symm]
  refine ⟨?_,by rw [e]; exact h⟩
  intro i j
  induction i using Fin.cases with
  | zero => exact (ht j).1
  | succ i =>
    change join x r i.succ ≠ y j
    rw [join_succ]
    exact (hh i j).1.symm

omit [Fintype V] in
theorem make_within {A : Finset V} (hx : x ∈ A) (hy : ∀ j, y j ∈ A)
    (hr : ∀ i, r i ∈ common c U y v (u i)) (hs : union U ⊆ A) :
    Within A (make x y r) := by
  refine ⟨?_,hy⟩
  intro i
  induction i using Fin.cases with
  | zero => exact hx
  | succ i =>
    change join x r i.succ ∈ A
    rw [join_succ]
    exact hs (inside (mem_filter.mp (hr i)).1)

#print axioms Rainbow.rows
#print axioms Rainbow.cols
#print axioms realize
end Bounds811.Twelve
