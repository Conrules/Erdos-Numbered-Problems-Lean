import ErdosGraph3.CubeFibresLift

/-!
# The mixed lift is cube-free

Among two triple fibres the extra copy on the smaller
side can see at most one neighbour on the larger side.
This precludes the projected six-cycle in either order.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {U : Type*} {S : Finset U} {R : U → U → Prop}

variable [LinearOrder S] {sym : ∀ ⦃x y⦄, R x y → R y x}
  {a b c x y z : Point S} {i j : S}

lemma one (h : (liftGraph S sym).Adj (.inr i) x) (e : base x = j.val)
    (le : i ≤ j) : x = .inl (j.val,false) := by
  rcases x with ⟨x,t⟩|x
  · rcases h.2.2 with p|p
    · exact congrArg Sum.inl (Prod.ext e p)
    exact (le.not_gt (p j e.symm)).elim
  exact h.2.2.elim

lemma large (p : (liftGraph S sym).Adj (.inr i) x)
    (q : (liftGraph S sym).Adj (.inr i) y) (e : base x = j.val)
    (f : base y = j.val) (r : x ≠ y) : j < i := by
  by_contra! w
  exact r ((one p e w).trans (one q f w).symm)

lemma above (h : Triple base a b c) (t : Triple base x y z)
    (e : base a = i.val) (f : base x = j.val)
    (ay : (liftGraph S sym).Adj a y) (az : (liftGraph S sym).Adj a z)
    (bx : (liftGraph S sym).Adj b x) (bz : (liftGraph S sym).Adj b z)
    (cx : (liftGraph S sym).Adj c x) (cy : (liftGraph S sym).Adj c y) : j < i := by
  obtain ⟨s,r,d⟩ := extra h
  have u : s = i := Subtype.ext (r.symm.trans e)
  subst s
  obtain ⟨xy,xz,yz,b,g⟩ := t
  rcases d with rfl|rfl|rfl
  · exact large ay az (b.symm.trans f) (g.symm.trans f) yz
  · exact large bx bz f (g.symm.trans f) xz
  exact large cx cy f (b.symm.trans f) xy

theorem six_free (S : Finset U) [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x) :
    SixFree base (liftGraph S sym) := by
  intro a b c x y z h t ay az bx bz cx cy
  obtain ⟨i,e,_⟩ := extra h
  obtain ⟨j,f,_⟩ := extra t
  exact (above h t e f ay az bx bz cx cy).not_gt
    (above t h f e bx.symm cx.symm ay.symm cy.symm az.symm bz.symm)

def Thin (R : U → U → Prop) : Prop :=
  ∀ ⦃x y a b⦄, R x a → R y a → R x b → R y b → x = y ∨ a = b

theorem cube_free (S : Finset U) [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x)
    (h : Thin R) : ¬ Q3 ⊑ liftGraph S sym :=
  project (small S) (fun _ _ _ _ p q r t => h p.2.1 q.2.1 r.2.1 t.2.1) (six_free S sym)

#print axioms above
#print axioms six_free
#print axioms cube_free
end Bounds576
