import ErdosGraph3.LocalFlagPoint

/-!
# Bounding joint fibres by two translations

If two distinct constraints have a common solution, it
gives one translation direction. A direction pairing to one
with the difference of the two constraints separates the
other translation coefficient.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open scoped Matrix

variable {F : Type} [Field F] {d n m L q : ℕ}

variable [Fintype F]

theorem joint (x y : Point F d) (e : x ≠ y) :
    Fintype.card F ^ 2 * #(nbr linked univ x ∩ nbr linked univ y) ≤
      Fintype.card F ^ d := by
  let A := nbr linked univ x ∩ nbr linked univ y
  rcases A.eq_empty_or_nonempty with a|a
  · change _ * #A ≤ _
    simp [a]
  obtain ⟨w,z⟩ := a
  have r := incident.mp (mem_inter.mp z).1
  have s := incident.mp (mem_inter.mp z).2
  have t : x.val - y.val ≠ 0 := sub_ne_zero.mpr (fun j => e (Subtype.ext j))
  obtain ⟨u,h⟩ := axis t
  let f : (F × F) × A → Fin d → F :=
    fun p => p.2.val.val + p.1.1 • w.val + p.1.2 • u
  have dot (p : (F × F) × A) : (x.val - y.val) ⬝ᵥ f p = p.1.2 := by
    unfold f
    rw [dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,h,
      sub_dotProduct,sub_dotProduct,r,s,incident.mp (mem_inter.mp p.2.property).1,
      incident.mp (mem_inter.mp p.2.property).2]
    simp
  have j (p : A) (b : F) : x.val ⬝ᵥ (p.val.val + b • w.val) = 1+b := by
    rw [dotProduct_add,dotProduct_smul,r,incident.mp (mem_inter.mp p.property).1]
    simp
  have inj : Function.Injective f := by
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨g,l⟩,v⟩ q
    have k := congrArg (fun w => (x.val - y.val) ⬝ᵥ w) q
    change (x.val - y.val) ⬝ᵥ f ((a,b),c) = (x.val - y.val) ⬝ᵥ f ((g,l),v) at k
    rw [dot,dot] at k
    change b = l at k
    subst l
    have i : c.val.val + a • w.val = v.val.val + g • w.val := add_right_cancel q
    have b₁ : a = g := add_left_cancel ((j c a).symm.trans
      ((congrArg (fun p => x.val ⬝ᵥ p) i).trans (j v g)))
    subst g
    exact Prod.ext rfl (Subtype.ext (Subtype.ext (add_right_cancel i)))
  have k := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,
    Fintype.card_fin,← sq] at k
  exact k

#print axioms joint
end Bounds667.Flags
