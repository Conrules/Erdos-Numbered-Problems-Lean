import ErdosGraph3.ChromaRamseyPairs

/-!
# Critical sets and a degree bound

On a minimal vertex set that cannot be painted with k
colours, every vertex has at least k neighbours in the set.
Use the original vertex type for the colourings.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

open Bounds627

def Critical (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ¬ Paint G S k ∧ ∀ T ⊂ S, Paint G T k

lemma critical [Fintype V] (h : G.chromaticNumber = ((k+1 : ℕ) : ℕ∞)) :
    ∃ S, Critical G S k := by
  let F := (univ : Finset V).powerset.filter fun T => ¬ Paint G T k
  have e : ¬ Paint G univ k := by
    intro u
    have t : k+1 ≤ k := by exact_mod_cast h.symm.le.trans (paint_all u).chromaticNumber_le
    omega
  obtain ⟨S,i,l⟩ := F.exists_min_image card
    ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr le_rfl,e⟩⟩
  refine ⟨S,(mem_filter.mp i).2,fun T u => ?_⟩
  by_contra! a
  exact (card_lt_card u).not_ge (l T (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),a⟩))

lemma Critical.long (h : Critical G S k) : k < #S := by
  by_contra! u
  obtain ⟨f,i,j⟩ := distinct_paint G S
  exact h.1 ⟨f,fun x a => (i x a).trans_le u,j⟩

lemma Critical.degree (h : Critical G S k) (i : x ∈ S) :
    k ≤ #(S.filter (G.Adj x)) := by
  obtain ⟨f,a,b⟩ := h.2 _ (erase_ssubset i)
  suffices u : range k ⊆ (S.filter (G.Adj x)).image f by
    simpa using (card_le_card u).trans card_image_le
  intro j g
  by_contra! l
  have t (y : V) (r : y ∈ S) (s : G.Adj x y) : f y ≠ j :=
    fun e => l (mem_image.mpr ⟨y,mem_filter.mpr ⟨r,s⟩,e⟩)
  apply h.1
  refine ⟨Function.update f x j,?_,?_⟩
  · intro y r
    by_cases e : y = x
    · simpa [e] using mem_range.mp g
    simpa [e] using a y (mem_erase.mpr ⟨e,r⟩)
  intro y r z w s
  by_cases e : y = x
  · subst y
    simpa [s.ne'] using (t z w s).symm
  by_cases d : z = x
  · subst z
    simpa [e] using t y r s.symm
  simpa [e,d] using b y (mem_erase.mpr ⟨e,r⟩) z (mem_erase.mpr ⟨d,w⟩) s

#print axioms critical
#print axioms Critical.long
#print axioms Critical.degree
end Bounds87
