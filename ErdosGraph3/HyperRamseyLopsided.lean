import ErdosGraph3.HyperRamseyTriples
import ErdosGraph3.LopsidedBlocks

/-!
# A lopsided local lemma for uniform Ramsey numbers

Opposite-colour dependence saves the full factor of two in the
finite criterion. The hypotheses also cover the case of fewer
than k vertices.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

lemma arbitrary_lopsided {V : Type} (P : Finset V) (k2 : 2 ≤ k.choose r)
    (h : exp 1*(k.choose r:ℝ)*((#P-r).choose (k-r):ℝ) ≤ 2^(k.choose r)) :
    #P < R r k := by
  by_contra! a
  obtain ⟨b,q⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.choose r ≠ 0)
  have s := system_of_blocks P q
  rw [q,Nat.cast_succ] at h
  have u : ∀ X ∈ blocks P r k, X ⊆ P.powersetCard r := by
    intro X i
    obtain ⟨Q,j,rfl⟩ := mem_image.mp i
    intro E g
    obtain ⟨v,m⟩ := mem_powersetCard.mp g
    exact mem_powersetCard.mpr ⟨v.trans (mem_powersetCard.mp j).1,m⟩
  have d := Nat.choose_pos (Nat.sub_le_sub_right ((size_le r k).trans a) r)
  obtain ⟨c,v⟩ := RamseyGaps.Lopsided.blocks s u (by omega) d h
  obtain ⟨Q,j,t,z,w⟩ := extract P a c
  apply v (Q.powersetCard r) (mem_image.mpr ⟨Q,mem_powersetCard.mpr ⟨j,t⟩,rfl⟩) z
  intro E g
  exact w E (mem_powersetCard.mp g).1 (mem_powersetCard.mp g).2

theorem lopsided (k2 : 2 ≤ k.choose r)
    (h : exp 1*(k.choose r:ℝ)*((n-r).choose (k-r):ℝ) ≤ 2^(k.choose r)) :
    n < R r k := by
  have e : #(univ : Finset (Fin n)) = n := by simp
  rw [←e] at h ⊢
  exact arbitrary_lopsided _ k2 h

theorem cost (k2 : 2 ≤ k.choose r) :
    (2:ℝ)^(k.choose r) <
      exp 1*(k.choose r:ℝ)*((R r k-r).choose (k-r):ℝ) :=
  lt_of_not_ge (fun h => (Nat.lt_irrefl _) (lopsided k2 h))

#print axioms lopsided
#print axioms cost
end Bounds562
