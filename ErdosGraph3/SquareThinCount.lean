import ErdosGraph3.SquareThinTrace

/-!
# Counting independent-set events

For a given S with e edges, the proportion of assignments making
S independent is at most 2 to the power −e. Use an injection
to the unrestricted coordinates, without a probability measure.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

lemma fixed_bits {W : Type} [Fintype W] [DecidableEq W]
    (B : Finset W) (F : Finset (Finset W))
    (u : ∀ σ ∈ F, ∀ τ ∈ F, ∀ t ∈ B, t ∈ σ ↔ t ∈ τ) :
    #F * 2^#B ≤ Fintype.card (Finset W) := by
  let f (σ : Finset W) := σ \ B
  have j : Set.InjOn f F := by
    intro σ a τ b e
    change σ \ B = τ \ B at e
    ext t
    by_cases i : t ∈ B
    · exact u σ a τ b t i
    simpa only [mem_sdiff,i,not_false_eq_true,and_true] using
      (show t ∈ σ \ B ↔ t ∈ τ \ B by rw [e])
  have h : F.image f ⊆ (univ \ B).powerset := by
    intro σ a
    obtain ⟨τ,_,rfl⟩ := mem_image.mp a
    exact mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) le_rfl)
  have b := card_le_card h
  rw [card_image_of_injOn j,card_powerset] at b
  refine (Nat.mul_le_mul_right _ b).trans_eq ?_
  rw [← pow_add,card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_finset]

variable [Fintype V]

def bad (G : SimpleGraph V) (S : Finset V) :=
  univ.filter (Miss G S)

theorem count (h : Thin G) (S : Finset V) :
    #(bad G S) * 2^#(edges G S) ≤ Fintype.card (Finset (Finset V)) := by
  rcases (bad G S).eq_empty_or_nonempty with e|⟨σ,j⟩
  · simp [e]
  have a {τ} (b : τ ∈ bad G S) : Miss G S τ := (mem_filter.mp b).2
  rw [← (a j).distinct h]
  exact fixed_bits (tags G S) _ fun _ v _ w _ i => (a v).agree (a w) i
#print axioms fixed_bits
#print axioms count
end Bounds667.Square
