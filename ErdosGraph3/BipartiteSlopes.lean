import ErdosGraph3.BipartiteRange
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Two fibre counts for arrays on nonzero field elements

There are q blocks of q−1 coordinates. An equation in a
nonzero variable has at most q−1 solutions over all blocks
in either of two situations. A homogeneous equation has just
one vanishing coefficient. An affine equation has nonvanishing
coefficients and its intercepts cover the field.
-/

noncomputable section
namespace Bounds558.Neighbor
open Finset
open scoped Classical
open Multiplicative

variable {K F I : Type} [Field K] [Field F]

section
variable [Fintype K] [Fintype I] [DecidableEq K]
    (card : Fintype.card I = Fintype.card K)
    {f : I × Kˣ → K}
include card

theorem skip (b : K) {i : I} (miss : ∀ y, f (i,y) ≠ b)
    (one : ∀ j, ∀ y z, f (j,y) = b → f (j,z) = b → y = z) :
    #(univ.filter fun u => f u = b) ≤ Fintype.card Kˣ := by
  let T := (univ : Finset I).erase i
  have n : #T = Fintype.card Kˣ := by
    simp [T,card_erase_of_mem,card,Fintype.card_units]
  rw [← n]
  apply card_le_card_of_injOn Prod.fst
  · rintro ⟨j,y⟩ hy
    exact mem_erase.mpr ⟨fun e => by
      change j = i at e
      subst j
      exact miss y (mem_filter.mp hy).2,mem_univ _⟩
  · rintro ⟨j,y⟩ hy ⟨k,z⟩ hz e
    change j = k at e
    subst k
    exact Prod.ext rfl (one j y z (mem_filter.mp hy).2 (mem_filter.mp hz).2)

theorem homogeneous (b : K) (d : I → K) (eq : ∀ j y, f (j,y) = d j * (y:K))
    (unique : ∃ i, ∀ j, d j = 0 ↔ j = i) :
    #(univ.filter fun u => f u = b) ≤ Fintype.card Kˣ := by
  obtain ⟨i,u⟩ := unique
  by_cases hb : b = 0
  · subst b
    rw [← card_univ]
    have h {j : I} {y : Kˣ} (w : f (j,y) = 0) : j = i := by
      rw [eq,mul_eq_zero,or_iff_left y.ne_zero] at w
      exact (u j).mp w
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    rintro ⟨j,y⟩ hy ⟨k,z⟩ hz e
    exact Prod.ext ((h (mem_filter.mp hy).2).trans (h (mem_filter.mp hz).2).symm) e
  apply skip card b (i := i)
  · intro y
    rw [eq,(u i).mpr rfl,zero_mul]
    exact Ne.symm hb
  intro j y z a c
  rw [eq] at a c
  have v : d j ≠ 0 := fun x => hb (by rw [← a,x,zero_mul])
  exact Units.ext (mul_left_cancel₀ v (a.trans c.symm))

theorem affine (b : K) (c d : I → K)
    (eq : ∀ j y, f (j,y) = c j + d j * (y:K)) (cov : Function.Surjective c)
    (nz : ∀ j, d j ≠ 0) :
    #(univ.filter fun u => f u = b) ≤ Fintype.card Kˣ := by
  obtain ⟨i,e⟩ := cov b
  apply skip card b (i := i)
  · intro y
    rw [eq,e]
    exact fun h => (mul_ne_zero (nz i) y.ne_zero) (add_left_cancel (h.trans (add_zero _).symm))
  intro j y z h g
  rw [eq] at h g
  exact Units.ext (mul_left_cancel₀ (nz j) (add_left_cancel (h.trans g.symm)))

end

variable (e : Multiplicative F ≃* Kˣ)

def value (a : F) : K := e (ofAdd a)

theorem nonzero (a : F) : value e a ≠ 0 := Units.ne_zero _

theorem inject : Function.Injective (value e) :=
  fun _ _ h => ofAdd.injective (e.injective (Units.ext h))

theorem covers {x : K} (h : x ≠ 0) : ∃ a, value e a = x := by
  obtain ⟨u,z⟩ := e.surjective (Units.mk0 x h)
  exact ⟨u.toAdd,congrArg Units.val z⟩

theorem vadd (a b : F) : value e (a+b) = value e a * value e b := by
  unfold value
  rw [ofAdd_add,map_mul,Units.val_mul]

def extend : Option F → K
  | none => 0
  | some a => value e a

theorem only (j : Option F) : extend e j = 0 ↔ j = none := by
  cases j with
  | none => exact iff_of_true rfl rfl
  | some j => simp [extend,nonzero]

theorem onto : Function.Surjective (extend e) := by
  intro x
  by_cases n : x = 0
  · exact ⟨none,n.symm⟩
  obtain ⟨a,h⟩ := covers e n
  exact ⟨some a,h⟩

theorem ratio {a b : F} (ne : a ≠ b) (x z : Kˣ) :
    ∃ u : F, ∀ j : F, (x:K)*value e (a*j) - (z:K)*value e (b*j) = 0 ↔ j = u := by
  obtain ⟨c,h⟩ := covers e (div_ne_zero z.ne_zero x.ne_zero)
  refine ⟨c/(a-b),fun j => ?_⟩
  have r : value e (a*j) = value e ((a-b)*j) * value e (b*j) := by
    rw [← vadd,sub_mul,sub_add_cancel]
  rw [sub_eq_zero,r,← mul_assoc,mul_left_inj' (nonzero e _),
    mul_comm (x:K),← eq_div_iff x.ne_zero,← h,(inject e).eq_iff,
    eq_div_iff (sub_ne_zero.mpr ne),mul_comm j]

#print axioms homogeneous
#print axioms affine
#print axioms ratio
end Bounds558.Neighbor
