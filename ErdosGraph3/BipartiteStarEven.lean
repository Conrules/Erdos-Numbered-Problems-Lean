import ErdosGraph3.BipartiteStarGrouping

/-!
# Pairing opposite steps on an odd cycle

An even degree bound allows a cyclic decomposition on
kt+1 vertices for every k. This includes t = 0.
-/

noncomputable section
namespace Bounds558.Star
open Finset SimpleGraph Real
open scoped Classical

open Moment (R forced ceiling)
variable {V I : Type} {n k s m t u d : ℕ}
  {C : Fin k → V → V → Prop}


open ZMod

theorem factor : ∃ C : Fin k → ZMod (2*(k*u)+1) → ZMod (2*(k*u)+1) → Prop,
    Cover C (2*u) := by
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin k × Fin u) =
    Fintype.card (Fin (k*u)) by simp)
  let B (i : Fin k) (j : Fin u) : ZMod (2*(k*u)+1) := ↑((e (i,j)).val+1)
  let C (i : Fin k) (x y : ZMod (2*(k*u)+1)) :=
    (∃ j, y-x = B i j) ∨ ∃ j, x-y = B i j
  have small (d : ZMod (2*(k*u)+1)) (a : d ≠ 0) (b : d.val ≤ k*u) :
      ∃ i j, d = B i j := by
    have g := ZMod.val_pos.mpr a
    obtain ⟨⟨i,j⟩,h⟩ := e.surjective ⟨d.val-1,by omega⟩
    refine ⟨i,j,?_⟩
    simp only [B,h, Nat.sub_add_cancel g, natCast_zmod_val]
  refine ⟨C,fun _ _ _ a => Or.symm a,?_,?_⟩
  · intro x y h
    have q := sub_ne_zero.mpr h.symm
    by_cases a : (y-x).val ≤ k*u
    · obtain ⟨i,j,b⟩ := small _ q a
      exact ⟨i,.inl ⟨j,b⟩⟩
    have g : (x-y).val ≤ k*u := by
      rw [←neg_sub,neg_val,if_neg q]
      omega
    obtain ⟨i,j,b⟩ := small _ (sub_ne_zero.mpr h) g
    exact ⟨i,.inr ⟨j,b⟩⟩
  intro i x
  refine ⟨(univ.image (fun j => x+B i j)) ∪ (univ.image (fun j => x-B i j)),?_,?_⟩
  · refine (card_union_le _ _).trans ((add_le_add card_image_le card_image_le).trans ?_)
    simp [two_mul]
  rintro y _ (⟨j,a⟩|⟨j,a⟩)
  · exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,by rw [←a];abel⟩)
  exact mem_union_right _ (mem_image.mpr ⟨j,mem_univ _,by rw [←a];abel⟩)

theorem evenDegree (a : 1 ≤ k) (b : Even t) : k*t+1 < R k 1 (t+1) := by
  obtain ⟨u,h⟩ := b
  obtain ⟨C,g⟩ := factor (k:=k) (u:=u)
  have d := g.lower a
  rw [ZMod.card,show 2*(k*u)=k*t by rw [h];ring,show 2*u=t by omega] at d
  exact d

#print axioms factor
#print axioms evenDegree
end Bounds558.Star
