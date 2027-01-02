import ErdosGraph3.BipartitePaletteBase

/-!
# Indexing nonzero powers by the first palette

For a field of order tr+1, the r labels with different
t-th powers represent every nonzero t-th power. Count all
products of a representative and a root of unity.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

variable {V W I J : Type} {F : Type} [Field F] {q r t k s p m n N : ℕ}
  {x y : V} {C : V → V → I}

open Bounds766.Powers Polynomial
variable {u : Labels F r t}

variable (u : Labels F r t)

def parameter (s : Fin r × ↥(nthRootsFinset t (1:F))) := u.val s.1 * s.2.val

lemma parameter_pow (a : 0 < t) (s : Fin r × ↥(nthRootsFinset t (1:F))) :
    parameter u s ^ t = u.val s.1 ^ t := by
  rw [parameter,mul_pow,(mem_nthRootsFinset a _).mp s.2.property,mul_one]

theorem parameter_inj (a : 0 < t) : Function.Injective (parameter u) := by
  intro x y b
  have c : x.1 = y.1 := u.uniq (by rw [← parameter_pow u a x,← parameter_pow u a y,b])
  refine Prod.ext c (Subtype.ext (mul_left_cancel₀ (u.nz x.1) ?_))
  unfold parameter at b
  rwa [← c] at b

variable [Fintype F]

theorem all_nonzero (a : 0 < t) (e : t*r+1 = Fintype.card F) :
    univ.image (parameter u) = univ.erase 0 := by
  apply eq_of_subset_of_card_le
  · intro v h
    obtain ⟨s,_,rfl⟩ := mem_image.mp h
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro w
    have i := parameter_pow u a s
    rw [w,zero_pow a.ne'] at i
    exact pow_ne_zero _ (u.nz _) i.symm
  rw [card_image_of_injective _ (parameter_inj u a),card_erase_of_mem (mem_univ _),
    card_univ,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
    roots_card (by rw [← e,Nat.add_sub_cancel];exact dvd_mul_right t r),← e,
    mul_comm r,Nat.add_sub_cancel]

theorem representative (a : 0 < t) (e : t*r+1 = Fintype.card F) (b : F) (v : b ≠ 0) :
    ∃ i : Fin r, b^t = u.val i ^ t := by
  have h : b ∈ univ.image (parameter u) := by rw [all_nonzero u a e];simp [v]
  obtain ⟨s,_,rfl⟩ := mem_image.mp h
  exact ⟨s.1,parameter_pow u a s⟩

#print axioms parameter_pow
#print axioms parameter_inj
#print axioms all_nonzero
#print axioms representative
end Bounds558.Palette
