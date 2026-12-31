import ErdosGraph3.PartiteLower
import ErdosGraph3.ConfigLinkCount

/-!
# Common links and binomial moments

Count extensions of a t-set by one point, then count ways
to extend it separately by every point in a given r-set.
The common link is taken on the same vertex type.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


lemma in_link : e ∈ link H x ↔ x ∉ e ∧ insert x e ∈ H := by
  constructor
  · intro i
    obtain ⟨f,j,rfl⟩ := mem_image.mp i
    obtain ⟨b,t⟩ := mem_filter.mp j
    exact ⟨notMem_erase _ _,by rwa [insert_erase t]⟩
  · rintro ⟨j,t⟩
    exact mem_image.mpr ⟨insert x e,mem_filter.mpr ⟨t,mem_insert_self _ _⟩,erase_insert j⟩

variable [Fintype V]

abbrev level (V : Type) [Fintype V] (t : ℕ) := (univ : Finset V).powersetCard t

abbrev stars (H : Finset (Finset V)) (e : Finset V) := univ.filter (fun x => e ∈ link H x)

def common (H : Finset (Finset V)) (t : ℕ) (D : Finset V) :=
  (level V t).filter (fun e => D ⊆ stars H e)

lemma common_size {D : Finset V} : Uniform (common H t D) t :=
  fun _ i => (mem_powersetCard.mp (mem_filter.mp i).1).2

lemma in_common {D : Finset V} (m : e ∈ common H t D) (i : x ∈ D) :
    x ∉ e ∧ insert x e ∈ H :=
  in_link.mp (mem_filter.mp ((mem_filter.mp m).2 i)).2

theorem first_moment (w : Uniform H (t+1)) :
    ∑ e ∈ level V t, #(stars H e) = (t+1) * #H := by
  rw [← sum_link w]
  refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun e x => e ∈ link H x) (s := level V t) (t := univ)).trans ?_
  apply sum_congr rfl
  intro x _
  congr 1
  ext e
  exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨mem_powersetCard.mpr
    ⟨subset_univ _,link_uniform w x h⟩,h⟩⟩

theorem binomial_moment (H : Finset (Finset V)) (t r : ℕ) :
    ∑ e ∈ level V t, (#(stars H e)).choose r = ∑ D ∈ level V r, #(common H t D) := by
  refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun e D => D ⊆ stars H e) (s := level V t) (t := level V r))
  refine sum_congr rfl fun e _ => ?_
  rw [← card_powersetCard]
  congr 1
  ext D
  rw [mem_powersetCard,bipartiteAbove,mem_filter,level,mem_powersetCard]
  exact ⟨fun h => ⟨⟨subset_univ _,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩

#print axioms in_link
#print axioms in_common
#print axioms first_moment
#print axioms binomial_moment
end Bounds1158
