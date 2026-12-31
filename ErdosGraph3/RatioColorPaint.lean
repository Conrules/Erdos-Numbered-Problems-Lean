import ErdosGraph3.RatioColorSet

/-!
# Restoring the deleted independent set

Use a new colour on the independent set. A natural-number labelling
restricted to the current domain avoids empty-domain exceptions.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

def Paint (G : SimpleGraph V) (S : Finset V) (k : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ x ∈ S, f x < k) ∧
    ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y

lemma fresh (h : Paint G (S \ T) k) (a : Gᶜ.IsClique (T : Set V)) :
    Paint G S (k+1) := by
  obtain ⟨f,w,v⟩ := h
  refine ⟨fun x => if x ∈ T then k else f x,?_,?_⟩
  · intro x i
    by_cases j : x ∈ T
    · simp [j]
    simpa only [if_neg j] using (w x (mem_sdiff.mpr ⟨i,j⟩)).trans (Nat.lt_succ_self k)
  intro x i y j l
  by_cases r : x ∈ T <;> by_cases s : y ∈ T
  · exact ((a r s l.ne).2 l).elim
  · simpa only [if_pos r,if_neg s] using (w y (mem_sdiff.mpr ⟨j,s⟩)).ne'
  · simpa only [if_neg r,if_pos s] using (w x (mem_sdiff.mpr ⟨i,r⟩)).ne
  simpa only [if_neg r,if_neg s] using
    v x (mem_sdiff.mpr ⟨i,r⟩) y (mem_sdiff.mpr ⟨j,s⟩) l

lemma paint_all [Fintype V] (h : Paint G univ k) : G.Colorable k := by
  obtain ⟨f,l,g⟩ := h
  exact ⟨Coloring.mk (fun x => ⟨f x,l x (mem_univ _)⟩)
    (fun {x y} a e => g x (mem_univ _) y (mem_univ _) a (congrArg Fin.val e))⟩
#print axioms fresh
#print axioms paint_all
end Bounds627
