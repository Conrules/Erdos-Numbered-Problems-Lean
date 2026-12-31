import ErdosGraph3.CubeHostBarrier
import ErdosGraph3.CubeHostExact

/-!
# Three off-diagonal neighbours are necessary in general

On a triangle take three fibres of size three. Between the
first two use all nine edges. To the third use six and
seven edges, respectively. This is cube-free with 22 edges.
The uniform seven-edge pattern gives only 21.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

abbrev I := Fin 3
abbrev Nine := I × I

def allowed (x y : Nine) : Prop :=
  y.1 ≠ 2 ∨ x.2 ≠ 2 ∨ (x.1 = 1 ∧ y.2 = 0)

def triangle : SimpleGraph Nine where
  Adj x y := x.1 ≠ y.1 ∧ allowed x y ∧ allowed y x
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ p => p.1 rfl⟩

def distinct (i j : I) := i ≠ j

lemma triangle_thin : Thin distinct := by
  unfold Thin distinct
  decide

lemma diameter : Three (Prod.fst : Nine → I) := by
  intro r inj h
  have e (i : Fin 4) : (r 0).1 = (r i).1 := by
    fin_cases i
    · rfl
    · exact h.1.1
    · exact h.1.2
    exact h.2
  have a : Function.Injective (Prod.snd ∘ r) :=
    fun i j w => inj (Prod.ext ((e i).symm.trans (e j)) w)
  have b := Fintype.card_le_of_injective _ a
  simp [I] at b

lemma barrier (i j : I) (h : i < j) : Obstruction triangle Prod.fst i j := by
  refine ⟨(i,2),rfl,?_⟩
  by_cases e : j = 2
  · left
    intro x y hx hy k l
    obtain ⟨_,m,_⟩ := hx
    obtain ⟨_,n,_⟩ := hy
    simp [allowed,k,l,e] at m n
    exact Prod.ext (k.trans l.symm) (m.2.trans n.2.symm)
  right
  intro x a
  obtain ⟨g,m,_⟩ := a
  simp [allowed] at m
  change i ≠ x.1 at g
  unfold I at *
  omega

theorem triangle_free : ¬Q3 ⊑ triangle := by
  apply obstruction_free (G := triangle) diameter (fun _ _ _ _ p q r s => triangle_thin p.1 q.1 r.1 s.1)
  intro i j h
  exact (lt_or_gt_of_ne h).imp (barrier i j) (barrier j i)

lemma triple_support : Supported triangle Prod.fst univ distinct := by
  refine ⟨?_,fun _ _ h => h.1⟩
  intro i
  have w : part (Prod.fst : Nine → I) i = univ.filter (fun x : Nine => x.1 = i) := by
    ext
    simp
  rw [w,flag,if_pos (mem_univ i)]
  fin_cases i <;> decide

lemma indicator {U : Type*} (R : U → U → Prop) (i j : U) {p : Prop} [Decidable p]
    (e : R i j ↔ p) : mark R i j = if p then 1 else 0 := by
  unfold mark
  exact if_congr e rfl rfl

lemma edges22 : triangle.edgeSet.ncard = 22 := by
  have a (x y : Nine) : mark triangle.Adj x y =
      if x.1 ≠ y.1 ∧ (y.1 ≠ 2 ∨ x.2 ≠ 2 ∨ (x.1 = 1 ∧ y.2 = 0)) ∧
        (x.1 ≠ 2 ∨ y.2 ≠ 2 ∨ (y.1 = 1 ∧ x.2 = 0)) then 1 else 0 := by
    exact indicator triangle.Adj x y Iff.rfl
  have h := incidences triangle
  simp_rw [a] at h
  have b : 2*triangle.edgeSet.ncard = 44 := by rw [← h]; decide
  omega

#print axioms triangle_thin
#print axioms triangle_free
#print axioms triple_support
#print axioms edges22
end Bounds576.Host
