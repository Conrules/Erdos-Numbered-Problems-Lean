import ErdosGraph3.SixFieldLabels

/-!
# At most two common neighbours

Fix distinct vertices x and y. A common neighbour lies on
one of two linear equations for its second coordinate. Each
equation has at most one solution because a zero coefficient
would imply x=y. Adjacency then fixes the column.
-/

noncomputable section
namespace Bounds766.FieldGraph
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {F : Type*} [Field F] {r : ℕ}

variable (u : Labels F r) {x y z v : Fin r × F}

def line (x y z : Fin r × F) (a : F) : Prop :=
  u.val y.1 * (x.2+z.2) = a * (y.2+z.2)

lemma signs (xz : (graph u).Adj x z) (yz : (graph u).Adj y z) :
    line u x y z (u.val x.1) ∨ line u x y z (-u.val x.1) := by
  have h : (u.val y.1 * (x.2+z.2))^2 = (u.val x.1 * (y.2+z.2))^2 := by
    rw [mul_pow,mul_pow,xz.2,yz.2]
    ring
  simpa only [line,neg_mul] using sq_eq_sq_iff_eq_or_eq_neg.mp h

lemma column (xz : (graph u).Adj x z) (xv : (graph u).Adj x v) (t : z.2 = v.2) :
    z = v := by
  refine Prod.ext (u.uniq (mul_left_cancel₀ (pow_ne_zero 2 (u.nz x.1)) ?_)) t
  rw [← xz.2,← xv.2,t]

lemma nondegenerate {a : F} (ne : x ≠ y) (aa : a^2 = (u.val x.1)^2)
    (p : line u x y z a) : u.val y.1 ≠ a := by
  intro eq
  unfold line at p
  rw [← eq] at p aa
  exact ne (Prod.ext (u.uniq aa.symm) (add_right_cancel (mul_left_cancel₀ (u.nz _) p)))

lemma unique_on_line {a : F} (ne : x ≠ y) (aa : a^2 = (u.val x.1)^2)
    (xz : (graph u).Adj x z) (xv : (graph u).Adj x v)
    (p : line u x y z a) (q : line u x y v a) : z = v := by
  apply column u xz xv
  apply mul_left_cancel₀ (sub_ne_zero.mpr (nondegenerate u ne aa p))
  unfold line at p q
  linear_combination p - q

variable [Fintype F]

theorem common (ne : x ≠ y) : #(joint (graph u) x y) ≤ 2 := by
  let S := joint (graph u) x y
  let B (a : F) := S.filter fun z => line u x y z a
  have price (a : F) (ha : a^2 = (u.val x.1)^2) : #(B a) ≤ 1 := by
    apply card_le_one.mpr
    intro z hz v hv
    obtain ⟨sz,p⟩ := mem_filter.mp hz
    obtain ⟨sv,q⟩ := mem_filter.mp hv
    exact unique_on_line u ne ha (mem_joint.mp sz).1 (mem_joint.mp sv).1 p q
  have t : S ⊆ B (u.val x.1) ∪ B (-u.val x.1) := by
    intro z hz
    obtain ⟨xz,yz⟩ := mem_joint.mp hz
    exact mem_union.mpr ((signs u xz yz).imp (fun p => mem_filter.mpr ⟨hz,p⟩)
      (fun q => mem_filter.mpr ⟨hz,q⟩))
  exact (card_le_card t).trans ((card_union_le _ _).trans
    (Nat.add_le_add (price _ rfl) (price _ (neg_sq _))))

#print axioms signs
#print axioms unique_on_line
#print axioms common
end Bounds766.FieldGraph
