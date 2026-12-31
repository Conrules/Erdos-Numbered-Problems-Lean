import ErdosGraph3.CubeHostFilled

/-!
# Counting the gain at selected loops

Completing a selected loop adds one edge. We keep both
the diagonal term in the ordered internal count and the
extra edge in the clique, even when the selection contains
every loop of the base.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {U : Type*} {S : Finset U} {R : U → U → Prop}
  {sym : ∀ ⦃x y⦄, R x y → R y x}

variable [LinearOrder S]

lemma toll_eq (sym : ∀ ⦃x y⦄, R x y → R y x) (i j : S) :
    toll R i j + toll R j i = mark R i.val j.val +
      (if j = i then mark R i.val i.val else 0) := by
  rcases lt_trichotomy i j with h|h|h
  · simp [toll,h.le,h.not_ge,h.ne']
  · subst j
    simp [toll]
  simp [toll,h.le,h.not_ge,h.ne,mark_sym sym j.val i.val]

lemma self_fee (R : U → U → Prop) (S : Finset U) :
    (∑ i : S, mark R i.val i.val) = selectedLoops R S :=
  sum_attach S (fun x => mark R x x)

lemma sum_toll (sym : ∀ ⦃x y⦄, R x y → R y x) :
    2*(∑ i : S, ∑ j : S, toll R i j) = insideSum R S + selectedLoops R S := by
  have e := sum_congr (s₁ := univ) rfl fun (i : S) _ =>
    sum_congr (s₁ := univ) rfl fun (j : S) _ => toll_eq sym i j
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] at e
  rw [sum_comm (f := fun i j : S => toll R j i),← two_mul,← inside_sum,self_fee] at e
  exact e

def enlarged (sym : ∀ ⦃x y⦄, R x y → R y x) (i : S) (x : U × Bool) :=
  mark (filled S sym).Adj (.inr i) (.inl x)

lemma loop_gain (sym : ∀ ⦃x y⦄, R x y → R y x) (i : S) (x : U) :
    (∑ b, extraMark sym i (x,b)) + (if x = i.val then mark R i.val i.val else 0) =
      ∑ b, enlarged sym i (x,b) := by
  rw [Fintype.sum_bool,Fintype.sum_bool]
  by_cases e : x = i.val
  · subst x
    have m : ¬permit i (i.val,true) := by
      rintro (p|p)
      · contradiction
      exact lt_irrefl i (p i rfl)
    have t : permit i (i.val,false) := Or.inl rfl
    by_cases a : R i.val i.val <;>
      simp [extraMark,enlarged,mark,liftGraph,filled,base,accepts,m,t,a]
  simp [extraMark,enlarged,mark,liftGraph,filled,base,accepts,e,Ne.symm e]

variable [Fintype U]

lemma total_gain (sym : ∀ ⦃x y⦄, R x y → R y x) (i : S) :
    (∑ x, extraMark sym i x) + mark R i.val i.val = ∑ x, enlarged sym i x := by
  have e := sum_congr (s₁ := univ) rfl fun x _ => loop_gain sym i x
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simpa only [sum_add_distrib,sum_ite_eq',mem_univ,if_true] using e

#print axioms sum_toll
#print axioms loop_gain
#print axioms total_gain
end Bounds576.Host
