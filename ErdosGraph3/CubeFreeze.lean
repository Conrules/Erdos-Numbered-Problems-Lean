import ErdosGraph3.CubePolynomial
import ErdosGraph3.CubeScore

/-!
# Fixing the coordinates outside a face

Every term in a restricted coefficient is obtained by adjoining
an arbitrary subset of the exterior one-bits. The face operation
preserves square-freeness. Averaging the restricted bias over the
exterior assignment recovers the original bias exactly.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I J X E : Finset V} {a : Rules V}

theorem powerset_sum {M : Type*} [AddCommMonoid M] (d : Disjoint X E) (f : Finset V → M) :
    ∑ s ∈ (X ∪ E).powerset, f s =
    ∑ u ∈ X.powerset, ∑ v ∈ E.powerset, f (u ∪ v) := by
  induction X using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i X hi ih =>
    have m := disjoint_insert_left.mp d
    have n : i ∉ X ∪ E := by simp [hi,m.1]
    rw [insert_union,sum_powerset_insert n,sum_powerset_insert hi,
      ih m.2 f,ih m.2 (fun t => f (insert i t))]
    simp only [insert_union]

def exterior (I J x : Finset V) := (x ∩ I) \ J

theorem exterior_sub (I J x : Finset V) : exterior I J x ⊆ I :=
  fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).2

theorem exterior_disjoint (I J x : Finset V) : Disjoint J (exterior I J x) :=
  disjoint_left.mpr fun _ h u => (mem_sdiff.mp u).2 h

def freeze (E : Finset V) (a : Rules V) : Rules V :=
  fun i s => ∑ t ∈ E.powerset, a i (s ∪ t)

def face (I J x : Finset V) (a : Rules V) := freeze (exterior I J x) a

theorem bits_paste (u : J ⊆ I) {i : V} (hi : i ∈ J) (x y : Finset V) :
    bits I i (paste J y x) = bits J i y ∪ exterior I J x := by
  ext b
  by_cases e : b ∈ J
  · simp [exterior,e,u e]
  · have n : b ≠ i := by rintro rfl; contradiction
    simp [exterior,e,n]

theorem eval_face (u : J ⊆ I) (a : Rules V) {i : V} (hi : i ∈ J) (x y : Finset V) :
    eval J (face I J x a) i y = eval I a i (paste J y x) := by
  have d : Disjoint (bits J i y) (exterior I J x) :=
    (exterior_disjoint I J x).mono_left (fun _ h => (mem_bits.mp h).2.2)
  rw [eval,eval,bits_paste u hi,powerset_sum d]
  rfl

theorem square_face (u : J ⊆ I) (h : SquareFree I (eval I a)) (x : Finset V) :
    SquareFree J (eval J (face I J x a)) := by
  intro i hi j hj e y ni nj r s t w
  rw [eval_face u _ hi] at r
  rw [eval_face u _ hi,paste_add_in hj] at s
  rw [eval_face u _ hj] at t
  rw [eval_face u _ hj,paste_add_in hi] at w
  exact h _ (u hi) _ (u hj) e (paste J y x) (by simp [hi,ni]) (by simp [hj,nj]) r s t w

theorem bias_face [Fintype V] (u : J ⊆ I) (a : Rules V) {i : V} (hi : i ∈ J) :
    (uniform V).E (fun x => bias (eval J (face I J x a)) i) = bias (eval I a) i := by
  simp only [bias,eval_face u _ hi]
  exact resample J (fun x => sign (eval I a i x))

#print axioms eval_face
#print axioms square_face
#print axioms bias_face
end Bounds86
