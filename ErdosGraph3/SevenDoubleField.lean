import ErdosGraph3.SevenDoubleProjection
import ErdosGraph3.SevenDoubleSupply

/-!
# A rectangular field construction avoiding the punctured cube

Each base point (i,y) has two copies. Join distinct vertices
when y+z=u(i)u(j), including the edge between the copies if
2y=u(i)². The label map u is injective in every characteristic.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {F I : Type*} [Field F] (u : I ↪ F)

def twins : SimpleGraph ((I × F) × Bool) where
  Adj a b := a ≠ b ∧ a.1.2+b.1.2 = u a.1.1*u b.1.1
  symm := by
    constructor
    intro a b h
    exact ⟨h.1.symm,by rw [add_comm,mul_comm]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem twins_collapse : Collapses Prod.fst (twins u) := by
  intro a b x y ax bx ay' by'
  have p := ax.2
  have q := bx.2
  have r := ay'.2
  have s := by'.2
  by_cases e : u a.1.1 = u b.1.1
  · rw [e] at p
    exact Or.inl (Prod.ext (u.injective e) (add_right_cancel (p.trans q.symm)))
  have t : u x.1.1 = u y.1.1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr e)
    linear_combination -p + q + r - s
  rw [t] at p
  exact Or.inr (Prod.ext (u.injective t) (add_left_cancel (p.trans r.symm)))

theorem twins_free : ¬corner ⊑ twins u := projected_free fst_two (twins_collapse u)

def twinHit (a : (I × F) × Bool) (i : I × Bool) : (I × F) × Bool :=
  ((i.1,u a.1.1*u i.1-a.1.2),i.2)

lemma twinHit_inj (a : (I × F) × Bool) : Function.Injective (twinHit u a) := by
  intro i j h
  exact Prod.ext (congrArg (fun t => t.1.1) h) (congrArg (fun t : (I × F) × Bool => t.2) h)

lemma twin_adj (a : (I × F) × Bool) (i : I × Bool) (h : twinHit u a i ≠ a) :
    (twins u).Adj a (twinHit u a i) :=
  ⟨Ne.symm h,by simp [twinHit,add_sub_cancel]⟩

variable [Fintype I] [Fintype F]

theorem twins_size :
    Fintype.card F * Fintype.card I * (2*Fintype.card I-1) ≤ (twins u).edgeSet.ncard := by
  have h := supply_one (G := twins u) (twinHit u) (twinHit_inj u)
    (fun a i => or_iff_not_imp_right.mpr (twin_adj u a i))
  simp only [Fintype.card_prod,Fintype.card_bool,mul_comm (Fintype.card I) 2,
    mul_comm (Fintype.card I) (Fintype.card F)] at h
  rw [mul_right_comm _ 2,mul_comm _ 2] at h
  omega

#print axioms twins_collapse
#print axioms twins_free
#print axioms twins_size
end Bounds766.Seven
