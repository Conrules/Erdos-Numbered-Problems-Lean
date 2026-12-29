import ErdosGraph3.WengerRoutes

/-!
# Recovering a path from its endpoints over a field

We use Wenger's graph with coordinates of degrees one and two.
For background on this family see arXiv:2311.04401. The two
residuals below determine both first coordinates along a path.
Only cancellation in a field is needed.
-/

noncomputable section
namespace Bounds766.Wenger
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {F : Type*} [Field F]

abbrev Point (F : Type*) := F × F × F

variable {x y a b u v : Point F}

def Inc (x a : Point F) :=
  x.2.1+a.2.1 = x.1*a.1 ∧ x.2.2+a.2.2 = x.1^2*a.1

def err (x y : Point F) := x.2.1+y.2.1-x.1*y.1
def err2 (x y : Point F) := x.2.2+y.2.2-x.1^2*y.1

lemma row_coord (r : Inc x a) (s : Inc b a) (h : x.1 = b.1) : x = b := by
  refine Prod.ext h (Prod.ext ?_ ?_)
  · exact add_right_cancel (r.1.trans ((congrArg (· * a.1) h).trans s.1.symm))
  exact add_right_cancel (r.2.trans ((congrArg (fun c => c^2 * a.1) h).trans s.2.symm))

lemma col_coord (r : Inc x a) (s : Inc x u) (h : a.1 = u.1) : a = u := by
  refine Prod.ext h (Prod.ext ?_ ?_)
  · exact add_left_cancel (r.1.trans ((congrArg (x.1 * ·) h).trans s.1.symm))
  exact add_left_cancel (r.2.trans ((congrArg (x.1^2 * ·) h).trans s.2.symm))

structure Along (x y a b : Point F) : Prop where
  xa : Inc x a
  ba : Inc b a
  by' : Inc b y
  ay : a ≠ y
  bx : b ≠ x

lemma Along.factor (p : Along x y a b) : err x y = (x.1 - b.1)*(a.1 - y.1) := by
  unfold err
  linear_combination p.xa.1 - p.ba.1 + p.by'.1

lemma Along.sep (p : Along x y a b) : x.1 ≠ b.1 :=
  fun e => p.bx (row_coord p.xa p.ba e).symm

lemma Along.nonzero (p : Along x y a b) : err x y ≠ 0 := by
  rw [p.factor]
  exact mul_ne_zero (sub_ne_zero.mpr p.sep)
    (sub_ne_zero.mpr fun e => p.ay (col_coord p.ba p.by' e))

lemma Along.recover (p : Along x y a b) : err2 x y = (x.1+b.1)*err x y := by
  rw [p.factor,err2]
  linear_combination p.xa.2 - p.ba.2 + p.by'.2

lemma Along.apart (p : Along x y a b) : ¬ Inc x y := fun h => p.nonzero (sub_eq_zero.mpr h.1)

theorem Along.unique (p : Along x y a b) (q : Along x y u v) : a = u ∧ b = v := by
  have h : b.1 = v.1 := add_left_cancel
    (mul_right_cancel₀ p.nonzero (p.recover.symm.trans q.recover))
  have e := row_coord p.by' q.by' h
  subst v
  have w := mul_left_cancel₀ (sub_ne_zero.mpr p.sep) (p.factor.symm.trans q.factor)
  exact ⟨col_coord p.xa q.xa (sub_left_inj.mp w),rfl⟩

#print axioms Along.factor
#print axioms Along.nonzero
#print axioms Along.recover
#print axioms Along.unique
end Bounds766.Wenger
