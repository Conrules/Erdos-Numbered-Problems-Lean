import ErdosGraph3.ColexThird

/-!
# The proposed target with a linear number of extra edges

The proposed extremizer has one vertex off the core.
Its Ramsey number is within 2^(n/3) of the ordinary
diagonal number throughout the indicated range.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

lemma target_shape (n t : ℕ) : Shape (knPlusTEdges n t) n t 1 := by
  let : DecidableEq (Option (Fin n)) := fun x y => Classical.propDecidable (x = y)
  let A := (univ : Finset (Fin n)).image Option.some
  let J := (univ : Finset (Fin n)).filter fun i => i.val < t
  have a : #A ≤ n := card_image_le.trans (by simp)
  have j : #J ≤ t := by
    rw [←card_range t]
    exact card_le_card_of_injOn Fin.val (fun i l => mem_range.mpr (mem_filter.mp l).2)
      (fun _ _ _ _ e => Fin.ext e)
  have b : univ \ A ⊆ {none} := by
    rintro (_|x) h
    · simp
    exact ((mem_sdiff.mp h).2 (mem_image_of_mem _ (mem_univ x))).elim
  refine ⟨A,J.image Option.some,image_mono Option.some (show J ⊆ univ from subset_univ _),a,card_image_le.trans j,
    ?_,?_⟩
  · exact (card_le_card b).trans (le_of_eq (card_singleton none))
  intro u i v q e
  obtain ⟨x,_,rfl⟩ := mem_image.mp i
  have l : v = none := mem_singleton.mp (b (mem_sdiff.mpr ⟨mem_univ v,q⟩))
  subst v
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ x,e⟩)

theorem target_range (l : 180 ≤ n) (s : 128*t ≤ n) :
    diag n ≤ diagonalGraphRamsey (knPlusTEdges n t) ∧
    (diagonalGraphRamsey (knPlusTEdges n t):ℝ) ≤ diag n + 2^((n:ℝ)/3) :=
  ⟨target_lower n t,(target_shape n t).third l s (by omega)⟩

#print axioms target_shape
#print axioms target_range
end Bounds545
