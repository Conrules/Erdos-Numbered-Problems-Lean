import ErdosGraph3.RainbowAPOrder

/-!
# Restricting the progression-free set to half the interval

We use the integer version of r₄. A translate of
a set lying in the second half of an interval has the
same size and the same obstruction to a progression.
-/

noncomputable section
namespace Bounds810.AP
open Finset SimpleGraph
open scoped Classical

variable {n m b h u v d e k : ℕ} {x y z w : Fin n} {S T : Finset ℕ}

lemma translate (f : FourFree S) (h : ∀ j ∈ S, b ≤ j) :
    FourFree (S.image (fun j => j-b)) := by
  intro _ _ _ _ p q r s a c
  obtain ⟨x,m,rfl⟩ := mem_image.mp p
  obtain ⟨y,l,rfl⟩ := mem_image.mp q
  obtain ⟨z,i,rfl⟩ := mem_image.mp r
  obtain ⟨w,j,rfl⟩ := mem_image.mp s
  have hx := h x m
  have hy := h y l
  have hz := h z i
  have hw := h w j
  rw [f m l i j (by omega) (by omega)]

lemma hereditary (f : FourFree S) (h : T ⊆ S) : FourFree T :=
  fun _ _ _ _ a b c d => f (h a) (h b) (h c) (h d)

theorem r4_split (a : n ≤ 2*b) : r4 n ≤ 2*r4 b := by
  obtain ⟨u,f,e⟩ := best_spec n
  let L := (best n).filter (fun j => j < b)
  let U := (best n).filter (fun j => ¬ j < b)
  have l : #L ≤ r4 b :=
    r4_max (fun _ p => mem_range.mpr (mem_filter.mp p).2) (hereditary f (filter_subset ..))
  have h (j : ℕ) (p : j ∈ U) : b ≤ j := not_lt.mp (mem_filter.mp p).2
  have t : U.image (fun j => j-b) ⊆ range b := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have g := mem_range.mp (u (mem_filter.mp hy).1)
    have k := h y hy
    exact mem_range.mpr (by omega)
  have w := r4_max t (translate (hereditary f (filter_subset ..)) h)
  rw [card_image_of_injOn (show Set.InjOn (fun j => j-b) (↑U : Set ℕ) from
    fun x px y py e => by have := h x px; have := h y py; change x-b = y-b at e; omega)] at w
  have d : #L + #U = #(best n) := card_filter_add_card_filter_not ..
  omega

#print axioms translate
#print axioms r4_split
end Bounds810.AP
