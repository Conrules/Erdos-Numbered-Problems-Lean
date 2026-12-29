import ErdosGraph3.PowerFieldLabels

/-!
# Encoding common neighbours by roots

When x and y are distinct, a quotient of the two
adjacency equations defines a t-th root. A linear equation
then determines the row, and adjacency determines the column.
-/

noncomputable section
namespace Bounds766.Powers
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Polynomial

variable {F : Type*} [Field F] {r t : ℕ}

variable (u : Labels F r t) {x y z v : Fin r × F}

def line (x y z : Fin r × F) (a : F) : Prop :=
  u.val y.1 * (x.2+z.2) = a * (y.2+z.2)

def slope (x y z : Fin r × F) : F := u.val y.1 * (x.2+z.2) / (y.2+z.2)

lemma denom (ht : 0 < t) (yz : (graph u).Adj y z) : y.2+z.2 ≠ 0 := by
  intro bad
  have v := yz.2
  rw [bad,zero_pow ht.ne'] at v
  exact mul_ne_zero (pow_ne_zero t (u.nz _)) (pow_ne_zero t (u.nz _)) v.symm

lemma slope_line (ht : 0 < t) (yz : (graph u).Adj y z) :
    line u x y z (slope u x y z) := by
  unfold slope line
  rw [div_mul_cancel₀ _ (denom u ht yz)]

lemma slope_eq (ht : 0 < t) (xz : (graph u).Adj x z) (yz : (graph u).Adj y z) :
    slope u x y z ^ t = u.val x.1 ^ t := by
  rw [slope,div_pow,div_eq_iff (pow_ne_zero t (denom u ht yz)),mul_pow,xz.2,yz.2]
  ring

lemma column (xz : (graph u).Adj x z) (xv : (graph u).Adj x v) (hz : z.2 = v.2) :
    z = v := by
  refine Prod.ext (u.uniq (mul_left_cancel₀ (pow_ne_zero t (u.nz x.1)) ?_)) hz
  rw [← xz.2,← xv.2,hz]

lemma nondegenerate {a : F} (ne : x ≠ y) (aa : a^t = (u.val x.1)^t)
    (p : line u x y z a) : u.val y.1 ≠ a := by
  intro eq
  unfold line at p
  rw [← eq] at p aa
  exact ne (Prod.ext (u.uniq aa.symm) (add_right_cancel (mul_left_cancel₀ (u.nz _) p)))

lemma unique_on_line {a : F} (ne : x ≠ y) (aa : a^t = (u.val x.1)^t)
    (xz : (graph u).Adj x z) (xv : (graph u).Adj x v)
    (p : line u x y z a) (q : line u x y v a) : z = v := by
  apply column u xz xv
  apply mul_left_cancel₀ (sub_ne_zero.mpr (nondegenerate u ne aa p))
  unfold line at p q
  linear_combination p - q

variable [Fintype F]

theorem common (ht : 0 < t) (ne : x ≠ y) : #(joint (graph u) x y) ≤ t := by
  apply le_trans _ (root_bound ((u.val x.1)^t))
  apply card_le_card_of_injOn (slope u x y)
  · intro z hz
    obtain ⟨a,b⟩ := mem_joint.mp hz
    exact (mem_nthRootsFinset ht _).mpr (slope_eq u ht a b)
  intro z hz v hv e
  obtain ⟨a,b⟩ := mem_joint.mp hz
  obtain ⟨c,d⟩ := mem_joint.mp hv
  exact unique_on_line u ne (slope_eq u ht a b) a c
    (slope_line u ht b) (by rw [e]; exact slope_line u ht d)

#print axioms slope_eq
#print axioms unique_on_line
#print axioms common
end Bounds766.Powers
