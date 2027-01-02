import ErdosGraph3.BipartitePaletteChoice
import ErdosGraph3.BipartitePaletteRamsey
import ErdosGraph3.EvenScaleGoal

/-!
# The recursive construction for Erdős 558

Take the projective line over a field of order tr+1, with
r labels at every point. The orthogonal pairs use any smaller
symmetric array on r positions. In particular, s² ≥ r with s
a prime power gives a seed using s colours.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

variable {V W I J : Type} {F : Type} [Field F] {q r t k s p m n N : ℕ}
  {x y : V} {C : V → V → I}

open Bounds766.Powers Polynomial
variable {u : Labels F r t}

theorem grow (e : IsPrimePow (t*r+1)) (a : 1 ≤ t) (g : Admits r s t) :
    Admits (r*(t*r+2)) (r+s) t := by
  obtain ⟨F,f,i,h⟩ := Bounds572.field_of_size e
  obtain ⟨u⟩ := labels_exist (F := F) a (show t*r < Fintype.card F by omega)
  obtain ⟨P,w⟩ := g
  obtain ⟨C,v⟩ := colour u a h.symm w
  apply v.admits _ _ le_rfl
  · rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_option,h]
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]

theorem recurse (e : IsPrimePow (t*r+1)) (a : 1 ≤ t)
    (g : Admits r s t) (b : r+s ≤ k) (f : Forces k 2 (t+1) N) : r*(t*r+2) < N :=
  ((grow e a g).shrink le_rfl b le_rfl).lower f

theorem seed (F : Type) [Field F] [Fintype F] [DecidableEq F] :
    Table (fun x y : F => x*y) 1 := by
  refine ⟨mul_comm,?_⟩
  intro x y ne b
  rw [card_le_one]
  intro i e j h
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  rw [sub_mul,sub_mul,(mem_filter.mp e).2,(mem_filter.mp h).2]

theorem square (h : IsPrimePow s) (v : n ≤ s^2) (a : 1 ≤ t) :
    Admits n s t := by
  obtain ⟨F,f,i,e⟩ := Bounds572.field_of_size h
  apply (lift_table (seed F)).admits _ e.le a
  rw [Fintype.card_prod,e,← sq]
  exact v

#print axioms grow
#print axioms recurse
#print axioms seed
#print axioms square
end Bounds558.Palette
