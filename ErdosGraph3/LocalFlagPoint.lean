import ErdosGraph3.LocalFlagBoard
import Mathlib.Data.Matrix.Mul

/-!
# The value-one dot product incidence relation

We work with all nonzero vectors, without choosing projective
representatives. The translates of a level-one fibre partition
the full vector space.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open scoped Matrix

variable {F : Type} [Field F] {d n m L q : ℕ}

abbrev Point (F : Type) [Field F] (d : ℕ) := {v : Fin d → F // v ≠ 0}

def linked (u v : Point F d) : Prop := u.val ⬝ᵥ v.val = 1

lemma symmetry (u v : Point F d) : linked u v ↔ linked v u := by
  rw [linked,linked,dotProduct_comm]

lemma axis {x : Fin d → F} (a : x ≠ 0) : ∃ v, x ⬝ᵥ v = 1 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp a
  exact ⟨Pi.single i (x i)⁻¹,by rw [dotProduct_single,mul_inv_cancel₀ h]⟩

variable [Fintype F]

theorem point_size (F : Type) [Field F] [Fintype F] (d : ℕ) :
    Fintype.card (Point F d) = Fintype.card F ^ d - 1 := by
  simp [Point]

lemma incident {x : Point F d} {y : Point F d} :
    y ∈ nbr linked univ x ↔ x.val ⬝ᵥ y.val = 1 := by simp [linked]

theorem row_size (x : Point F d) :
    Fintype.card F * #(nbr linked univ x) = Fintype.card F ^ d := by
  obtain ⟨v,h⟩ := axis x.property
  let A := nbr linked univ x
  let f : F × A → Fin d → F := fun p => p.2.val.val + p.1 • v
  have dot (p : F × A) : x.val ⬝ᵥ f p = 1 + p.1 := by
    unfold f
    rw [dotProduct_add,incident.mp p.2.property,dotProduct_smul,h,
      smul_eq_mul,mul_one]
  have inj : Function.Injective f := by
    rintro ⟨a,y⟩ ⟨b,z⟩ e
    have t := congrArg (fun w => x.val ⬝ᵥ w) e
    change x.val ⬝ᵥ f (a,y) = x.val ⬝ᵥ f (b,z) at t
    rw [dot,dot] at t
    have va : a = b := add_left_cancel t
    subst b
    exact Prod.ext rfl (Subtype.ext (Subtype.ext (add_right_cancel e)))
  have surj : Function.Surjective f := by
    intro w
    let b := x.val ⬝ᵥ w - 1
    have i : x.val ⬝ᵥ (w - b • v) = 1 := by
      rw [dotProduct_sub,dotProduct_smul,h,smul_eq_mul,mul_one]
      unfold b
      ring
    have a : w - b • v ≠ 0 := by
      intro u
      rw [u,dotProduct_zero] at i
      exact zero_ne_one i
    exact ⟨(b,⟨⟨_,a⟩,incident.mpr i⟩),sub_add_cancel _ _⟩
  have u := Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_fin] at u
  exact u

#print axioms point_size
#print axioms incident
#print axioms row_size
end Bounds667.Flags
