import ErdosGraph3.ConfigLargest

/-!
# Bounding the residual family

No nonempty flexible residual subfamily Q can span at
most h|Q| points. Otherwise one could place Q first and
then the largest family to get a still larger one. This
gives an inductive bound on the total edge count.
-/

noncomputable section
namespace Bounds1157
open Finset Filter
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}

lemma Largest.partition (w : Largest H S h) (a : Uniform H (h+1)) :
    #(ground H) = #(ground S) + #(ground (H \ S)) := by
  have z : Disjoint (ground S) (ground (H \ S)) := by
    apply disjoint_left.mpr
    intro x i m
    obtain ⟨e,p,q⟩ := mem_biUnion.mp m
    exact disjoint_left.mp (w.boundary a p).1 i q
  have u : ground H = ground S ∪ ground (H \ S) := by
    rw [← ground_union,union_sdiff_of_subset w.sub]
  rw [u,card_union_of_disjoint z]

def Thin (H : Finset (Finset V)) (h t : ℕ) : Prop :=
  ∀ ⦃F⦄, F ⊆ H → F.Nonempty → Flex h F → #F ≤ t ∧ #(ground F) = h * #F+1

lemma Largest.rest (w : Largest H S h) : Thin (H \ S) h #S := by
  intro F i b v
  have y := i.trans sdiff_subset
  refine ⟨w.max y v,le_antisymm v.full ?_⟩
  by_contra! p
  have d := disjoint_of_subset_left i disjoint_sdiff_self_left
  have q := w.max (union_subset y w.sub) (v.join w.flex d (by omega))
  rw [card_union_of_disjoint d] at q
  have := card_pos.mpr b
  omega

lemma Thin.total (a : Uniform H (h+1)) (u : Thin H h t) :
    (h*t+1)* #H ≤ t * #(ground H) := by
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases m : H.Nonempty
    · obtain ⟨S,w⟩ := largest a m
      obtain ⟨i,z⟩ := u w.sub w.nonempty w.flex
      have p := ih (H \ S) (sdiff_ssubset w.sub w.nonempty) (a.sub sdiff_subset)
        (fun _ b => u (b.trans sdiff_subset))
      have b := card_sdiff_add_card_eq_card w.sub
      rw [w.partition a,z]
      linarith only [i,p,congrArg (fun j => (h*t+1)*j) b]
    · simp [not_nonempty_iff_eq_empty.mp m]

lemma Largest.estimate (w : Largest H S h) (a : Uniform H (h+1)) (b : #S < #H) :
    (h * #S + 1) * #H ≤ #S * #(ground H) := by
  have y := card_sdiff_add_card_eq_card w.sub
  obtain ⟨e,m⟩ := card_pos.mp (show 0 < #(H \ S) by omega)
  have t := Thin.total (a.sub sdiff_subset) w.rest
  rw [w.partition a,(w.boundary a m).2]
  linarith only [t,congrArg (fun j => (h * #S+1)*j) y]

#print axioms Largest.partition
#print axioms Largest.rest
#print axioms Thin.total
#print axioms Largest.estimate
end Bounds1157
