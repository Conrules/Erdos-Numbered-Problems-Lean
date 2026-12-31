import ErdosGraph3.CubeFibresFree
import ErdosGraph3.SquaresSum

/-!
# Counting ordinary and extra copies separately

The doubled part contributes four incidences for each
ordered related pair, with a correction of two per loop.
The extra copies form an independent set.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U : Type*} {S : Finset U} {R : U → U → Prop}

open Bounds766.Squares

def mark (R : U → U → Prop) (x y : U) : ℕ := if R x y then 1 else 0

lemma mark_sym (sym : ∀ ⦃x y⦄, R x y → R y x) (x y : U) :
    mark R x y = mark R y x := by
  unfold mark
  simp [show R x y ↔ R y x from ⟨fun h => sym h,fun h => sym h⟩]

variable [Fintype U]

def count (R : U → U → Prop) (x : U) := ∑ y, mark R x y

lemma incidences (G : SimpleGraph U) :
    ∑ x, ∑ y, mark G.Adj x y = 2*G.edgeSet.ncard := by
  rw [← total_degree]
  exact sum_congr rfl fun x _ => by rw [D,ns,card_filter]; rfl

lemma parts {W : Type*} [Fintype W] (G : SimpleGraph (U ⊕ W))
    (e : ∀ i j : W, ¬G.Adj (.inr i) (.inr j)) :
    2*G.edgeSet.ncard =
      (∑ x : U, ∑ y : U, mark G.Adj (.inl x) (.inl y)) +
        2*∑ i : W, ∑ x : U, mark G.Adj (.inr i) (.inl x) := by
  have m (x : U) (i : W) : mark G.Adj (.inl x) (.inr i) =
      mark G.Adj (.inr i) (.inl x) := mark_sym (fun _ _ r => r.symm) _ _
  have z (i j : W) : mark G.Adj (.inr i) (.inr j) = 0 := by simp [mark,e]
  rw [← incidences]
  simp only [Fintype.sum_sum_type,sum_add_distrib,m,z,sum_const_zero,add_zero]
  rw [sum_comm (f := fun x i => mark G.Adj (.inr i) (.inl x))]
  omega

variable [LinearOrder S]

def ordMark (S : Finset U) [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x)
    (x y : U × Bool) := mark (liftGraph S sym).Adj (.inl x) (.inl y)

omit [Fintype U] in
lemma ord_pair (S : Finset U) [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x)
    (x y : U) :
    (∑ i : Bool, ∑ j : Bool, ordMark S sym (x,i) (y,j)) +
      (if y = x then 2*mark R x x else 0) = 4*mark R x y := by
  by_cases e : y = x
  · subst y
    by_cases t : R x x <;> simp [ordMark,liftGraph,mark,base,accepts,t]
  by_cases t : R x y <;> simp [ordMark,liftGraph,mark,base,accepts,e,Ne.symm e,t]

lemma ordinary (S : Finset U) [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x) :
    (∑ x, ∑ y, ordMark S sym x y) + 2*(∑ x, mark R x x) = 4*∑ x, count R x := by
  have h (x : U) : (∑ i : Bool, ∑ y, ∑ j : Bool, ordMark S sym (x,i) (y,j)) +
      2*mark R x x = 4*count R x := by
    rw [sum_comm]
    have g := sum_congr (s₁ := univ) rfl fun y _ => ord_pair S sym x y
    simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,← Finset.mul_sum,count] using g
  simp only [Fintype.sum_prod_type,Finset.mul_sum,← sum_add_distrib,h]

#print axioms incidences
#print axioms parts
#print axioms ord_pair
#print axioms ordinary
end Bounds576
