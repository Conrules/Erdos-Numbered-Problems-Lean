import ErdosGraph3.ConfigLinkLift
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# An initial segment on a prescribed vertex set

Delete the last element of the colex segment as often as
needed. In particular up to binom(k,r) sets can be taken
inside the first k vertices.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


open Finset.Colex

lemma initial_part {C : Finset (Finset (Fin n))} (b : IsInitSeg C r) (p : m ≤ #C) :
    ∃ F ⊆ C, #F = m ∧ IsInitSeg F r := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases d : m = #C
    · exact ⟨C,Subset.refl _,d.symm,b⟩
    obtain ⟨e,i,q⟩ := exists_max_image C toColex (card_pos.mp (by omega))
    have z : IsInitSeg (C.erase e) r := by
      refine ⟨fun _ t => b.1 (mem_of_mem_erase t),?_⟩
      intro f g u v
      have w := mem_of_mem_erase u
      apply mem_erase.mpr
      refine ⟨?_,b.2 w v⟩
      intro y
      subst g
      exact (q f w).not_gt v.1
    obtain ⟨F,h,a,c⟩ := ih (C.erase e) (erase_ssubset i) z
      (by rw [card_erase_of_mem i]; omega)
    exact ⟨F,h.trans (erase_subset ..),a,c⟩

lemma on_first (q : k < n) (p : m ≤ k.choose r) :
    ∃ (D : Finset (Fin n)) (F : Finset (Finset (Fin n))), #D = k ∧
      F ⊆ D.powersetCard r ∧ #F = m ∧ IsInitSeg F r := by
  let D := (univ : Finset (Fin k)).map (Fin.castLEEmb q.le)
  have z : #D = k := by simp [D]
  have i (x : Fin n) : x ∈ D ↔ x < (⟨k,q⟩ : Fin n) := by
    constructor
    · intro a
      obtain ⟨y,_,rfl⟩ := mem_map.mp a
      exact y.isLt
    · intro a
      exact mem_map.mpr ⟨⟨x.val,a⟩,mem_univ _,rfl⟩
  have b : IsInitSeg (D.powersetCard r) r := by
    refine ⟨Set.sized_powersetCard _ _,?_⟩
    intro e f m h
    refine mem_powersetCard.mpr ⟨?_,h.2⟩
    intro x y
    apply (i x).mpr
    exact forall_lt_mono h.1.le (fun t u => (i t).mp ((mem_powersetCard.mp m).1 u)) x y
  obtain ⟨F,i',a,d⟩ := initial_part b (by rw [card_powersetCard,z]; exact p : m ≤ _)
  exact ⟨D,F,z,i',a,d⟩

#print axioms initial_part
#print axioms on_first
end Bounds1157.Links
