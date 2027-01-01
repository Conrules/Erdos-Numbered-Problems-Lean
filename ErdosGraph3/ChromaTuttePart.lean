import ErdosGraph3.ChromaTutteLinks

/-!
# A saving for each part of the separator

With maximum degree at most t the ordered pair count
on each nonempty class of size s is at most (s−1)(t+1).
When edges do not cross between labels, the savings add.
-/

noncomputable section
namespace Bounds87.Separator
open Finset SimpleGraph Real
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

lemma Capped.save (h : Capped G t) (i : S.Nonempty) :
    links G S S + (t+1) ≤ #S * (t+1) := by
  have p : 1 ≤ #S := card_pos.mpr i
  by_cases l : #S ≤ t+1
  · nlinarith only [local_cap G S,p,l]
  rw [mul_add,mul_one]
  exact Nat.add_le_add (h.cost S S) (by omega)

lemma Capped.label (h : Capped G t) (f : V → W)
    (b : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x = f y) :
    links G S S + #(S.image f) * (t+1) ≤ #S * (t+1) := by
  let F (w : W) := S.filter fun v => f v = w
  have l (w : W) (i : w ∈ S.image f) :
      (∑ x ∈ F w, #(S.filter (G.Adj x))) + (t+1) ≤ #(F w) * (t+1) := by
    obtain ⟨x,j,rfl⟩ := mem_image.mp i
    have u := h.save (S := F (f x)) ⟨x,mem_filter.mpr ⟨j,rfl⟩⟩
    refine le_trans (Nat.add_le_add_right (sum_le_sum ?_) _) u
    intro z r
    obtain ⟨a,e⟩ := mem_filter.mp r
    apply card_le_card
    intro y g
    obtain ⟨q,v⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨q,(b z a y q v).symm.trans e⟩,v⟩
  have q : ∀ x ∈ S, f x ∈ S.image f := fun _ i => mem_image_of_mem _ i
  have g := sum_le_sum l
  unfold F at g
  rw [sum_add_distrib,sum_fiberwise_of_maps_to q,sum_const,smul_eq_mul,←sum_mul,
    ← card_eq_sum_card_fiberwise q] at g
  exact g

#print axioms Capped.save
#print axioms Capped.label
end Bounds87.Separator
