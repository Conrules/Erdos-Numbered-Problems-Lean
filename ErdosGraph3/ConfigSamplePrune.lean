import ErdosGraph3.ConfigSampleLog

/-!
# Avoiding a whole sequence of forbidden sizes

For every 2 ≤ j ≤ s forbid all families of j edges
on at most hj+t vertices. A Bernoulli sample followed
by simultaneous deletion pays for each such violation
at most its number of edges.
-/

noncomputable section
namespace Bounds1157.Sample
open Finset Filter Bounds766
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t v : ℕ} {ε c p : ℝ}

def violations (h t s : ℕ) (H : Finset (Finset V)) :=
  H.powerset.filter (fun F => 2 ≤ #F ∧ #F ≤ s ∧ Rank.order F ≤ h * #F+t)

lemma mem_bad : F ∈ violations h t s H ↔
    F ⊆ H ∧ 2 ≤ #F ∧ #F ≤ s ∧ Rank.order F ≤ h * #F+t := by
  simp [violations]

def Sound (h t s : ℕ) (F : Finset (Finset V)) :=
  ∀ j, 2 ≤ j → j ≤ s → Avoid F (h*j+t) j

lemma prune_sound (p : S ⊆ H) :
    Sound h t s (Rank.prune (violations h t s H) S) := by
  intro j a b F i w
  by_contra! m
  have y := i.trans (Rank.prune_sub _ _)
  obtain ⟨e,q⟩ := card_pos.mp (show 0 < #F by omega)
  have z : F ∈ violations h t s H := by
    refine mem_bad.mpr ⟨y.trans p,by omega,by omega,?_⟩
    rw [w]
    exact m
  exact (mem_sdiff.mp (i q)).2 (mem_biUnion.mpr ⟨F,mem_filter.mpr ⟨z,y⟩,q⟩)

def charge (h t s : ℕ) (H : Finset (Finset V)) (p : ℝ) :=
  ∑ F ∈ violations h t s H, p^#F * #F

lemma sample (H : Finset (Finset V)) (a : 0 ≤ p) (b : p ≤ 1) (h t s : ℕ) :
    ∃ S ⊆ H, Sound h t s S ∧ (#H:ℝ)*p ≤ #S+charge h t s H p := by
  let B := violations h t s H
  obtain ⟨I,i,w⟩ := Rank.choose_sample a b H
    (fun I => (#I:ℝ) - Rank.charges B (fun F => #F) I)
  refine ⟨Rank.prune B I,(Rank.prune_sub _ _).trans i,prune_sound i,?_⟩
  simp only [mul_sub,sum_sub_distrib,Rank.expected_size] at w
  have y : ∀ F ∈ B, F ⊆ H := fun F m => (mem_bad.mp m).1
  rw [Rank.expected_charges p (fun F => #F) y] at w
  change (#H:ℝ)*p ≤ #(Rank.prune B I)+(∑ F ∈ B, p^#F * #F)
  linarith only [w,Rank.prune_cost B I]

#print axioms mem_bad
#print axioms prune_sound
#print axioms sample
end Bounds1157.Sample
