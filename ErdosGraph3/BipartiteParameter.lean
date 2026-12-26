import ErdosGraph3.BipartiteTable
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A parameter for the two-block construction

In an odd field of order greater than three there is a
nonzero a for which a^2-4 is a nonsquare. Otherwise the
map u to u + 1/u on nonzero elements hits every nonzero
element. Finiteness would make it injective, so inversion
would fix every unit.
-/

noncomputable section
namespace Bounds558
open Finset
variable {K : Type} [Field K]

def Good (a : K) : Prop := a ≠ 0 ∧ ∀ y : K, y^2 ≠ a^2-4

theorem Good.nonzero {a : K} (h : Good a) : a^2-4 ≠ 0 :=
  fun e => h.2 0 (by rw [e,zero_pow (by decide : 2 ≠ 0)])

def pair (x : Kˣ) : K := (x:K) + (↑(x⁻¹):K)

theorem hit_pair (two : (2:K) ≠ 0) {a y : K} (e : y^2 = a^2-4) :
    ∃ x : Kˣ, pair x = a := by
  let u := (a+y)/2
  let v := (a-y)/2
  have uv : u*v = 1 := by
    unfold u v
    rw [div_mul_div_comm,div_eq_iff (mul_ne_zero two two),one_mul]
    linear_combination -e
  let x : Kˣ := ⟨u,v,uv,(mul_comm v u).trans uv⟩
  have p : pair x = u+v := rfl
  refine ⟨x,p.trans ?_⟩
  unfold u v
  rw [← add_div,div_eq_iff two]
  ring

theorem parameter [Fintype K] [DecidableEq K] (two : (2:K) ≠ 0)
    (size : 3 < Fintype.card K) : ∃ a : K, Good a := by
  by_contra! no
  have ex (a : Kˣ) : ∃ x, pair x = (a : K) := by
    by_contra z
    exact no a ⟨a.ne_zero,fun y e => z (hit_pair two e)⟩
  choose f hf using ex
  have inj : Function.Injective f := by
    intro x y e
    apply Units.ext
    rw [← hf x,← hf y,e]
  have all (x : Kˣ) : x = 1 ∨ x = -1 := by
    obtain ⟨u,hu⟩ := Finite.surjective_of_injective inj x
    obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj (x⁻¹)
    have e : u = v := by
      apply Units.ext
      rw [← hf u,← hf v,hu,hv,pair,pair,inv_inv,add_comm]
    have a : x = x⁻¹ := hu.symm.trans (by rw [e,hv])
    have b : (x:K)^2 = 1 := by
      rw [pow_two,show (x:K) * (x:K) = (x:K) * (↑(x⁻¹) : K) from
        congrArg (fun z : Kˣ => (x:K)*(z:K)) a,Units.mul_inv]
    exact (sq_eq_one_iff.mp b).imp (fun p => Units.ext p) (fun p => Units.ext p)
  have sub : (univ : Finset Kˣ) ⊆ {1,-1} := by
    intro x _
    simpa only [mem_insert,mem_singleton] using all x
  have a := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_univ,Fintype.card_units,card_singleton] at a
  omega

#print axioms parameter
end Bounds558
