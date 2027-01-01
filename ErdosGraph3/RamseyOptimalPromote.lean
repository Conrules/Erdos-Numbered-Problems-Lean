import ErdosGraph3.RamseyOptimalRealize

/-!
# Discarding all but at most one leaf on the smaller side

Discarding that side promotes the large subtree. Keeping one leaf
instead gives the same subtree one extra initial singleton. The
pre-existing initial singletons can all be kept.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

variable {s a₀ s' y₀ : Tag}

lemma extend_more (g : Extend t i u) (h : Extend u j v) : Extend t (i+j) v := by
  induction h with
  | zero => exact g
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

lemma View.more (g : View t d p q) (h : Extend t i u) : View u (d+i) p q :=
  ⟨g.low,g.order,g.sides.imp (fun e => extend_more e h) (fun e => extend_more e h)⟩

lemma View.discard (g : View t d p q) (h : Minor v q) :
    ∃ w, Minor w t ∧ Extend v d w := by
  rcases g.sides with a|a
  · exact a.select (.right h) le_rfl
  exact a.select (.left h) le_rfl

lemma View.retain (g : View t d p q) (h : Minor v q) :
    ∃ w, Minor w t ∧ Extend v (d+1) w := by
  rw [add_comm]
  rcases g.sides with a|a
  · obtain ⟨w,i,j⟩ := a.select (.both (singleton p) h) le_rfl
    exact ⟨_,i,extend_more (Extend.left (.zero v)) j⟩
  obtain ⟨w,i,j⟩ := a.select (.both h (singleton p)) le_rfl
  exact ⟨_,i,extend_more (Extend.right (.zero v)) j⟩

lemma View.pair (g : View t d p q) (h : Minor v q) (b : 2 ≤ mass v) :
    ∃ w x, Minor w t ∧ View w 0 x v ∧ mass x = 2 := by
  obtain ⟨x,e,a⟩ := trim (by decide : 0 < 2) g.low
  obtain ⟨w,i,j⟩ := g.select e h (Nat.zero_le _) a.ge (by omega)
  exact ⟨w,x,i,j,a⟩

#print axioms View.discard
#print axioms View.retain
#print axioms View.pair
end Bounds562.Step.Optimal
