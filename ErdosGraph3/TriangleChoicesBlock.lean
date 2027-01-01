import ErdosGraph3.TriangleChoicesExchange

/-!
# Cost of avoiding one pattern

From an assignment missing every desired pattern, overwrite one
block arbitrarily. The old block avoids its desired pattern and
all disjoint tests are still missed. The encoding is reversible.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {X Y : Type} [DecidableEq Y]
  {D B : Finset Y} {x y : X} {A : Finset X}
  {U : X → Finset Y} {f : X → Finset Y} {d r m n k b w t : ℕ}

def tail (U : X → Finset Y) (A : Finset X) (x : X) :=
  A.filter fun y => Disjoint (U x) (U y)

variable [Fintype Y]

def missed (U f : X → Finset Y) (A : Finset X) :=
  univ.filter (fun σ : Finset Y => ∀ i ∈ A, σ ∩ U i ≠ f i)

lemma avoids {σ : Finset Y} :
    σ ∈ missed U f A ↔ ∀ i ∈ A, σ ∩ U i ≠ f i := by simp only [missed,mem_filter,mem_univ,true_and]

theorem block (j : x ∈ A) (s : f x ⊆ U x) :
    #(missed U f A) * 2^#(U x) ≤
    #(missed U f (tail U A x)) * (2^#(U x) - 1) := by
  let P := missed U f A ×ˢ (U x).powerset
  let Q := missed U f (tail U A x) ×ˢ ((U x).powerset.erase (f x))
  have t : Set.MapsTo (change (U x)) P Q := by
    rintro ⟨σ,B⟩ i
    obtain ⟨a,b⟩ := mem_product.mp i
    apply mem_product.mpr
    constructor
    · apply avoids.mpr
      intro y e
      obtain ⟨v,l⟩ := mem_filter.mp e
      rw [change,outside σ (mem_powerset.mp b) l]
      exact avoids.mp a y v
    exact mem_erase.mpr ⟨avoids.mp a x j,mem_powerset.mpr inter_subset_right⟩
  have v : Set.InjOn (change (U x)) P := by
    intro u i w k e
    rw [← involution (u := u) (mem_powerset.mp (mem_product.mp i).2),
        e,involution (mem_powerset.mp (mem_product.mp k).2)]
  have a := card_le_card_of_injOn _ t v
  simpa only [P,Q,card_product,card_erase_of_mem (mem_powerset.mpr s),card_powerset] using a
#print axioms avoids
#print axioms block
end Bounds667.Choices
