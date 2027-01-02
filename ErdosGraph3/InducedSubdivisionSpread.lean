import ErdosGraph3.InducedSubdivisionForce

/-!
# Each active path is taken in full

Induct on the distance from one internal vertex. Both endpoints
are forced as well as every internal vertex.
-/

noncomputable section
namespace Bounds614.Subdivision
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg)
open Bounds667 (edges edge_rep edge_subset star_card pair_mem to_pair)
open Sum (inl inr)
open Assembly (Supported Exterior Witness)
variable {B E : Type} {A : Finset B} {P Q : Finset E}
  {S T Y : Finset (B ⊕ E × ℕ)} {e f : E} {x y z : B}
  {k n m d p q r t i j : ℕ}

variable (D : Network B E)

lemma spread (h : Supported (graph D) Y (inl z)) (l : 0 < i) (u : i < D.span e)
    (a : point D e i ∈ Y) : ∀ j ≤ D.span e, point D e j ∈ Y := by
  have b (m : ℕ) : ∀ j ≤ D.span e, j ≤ i+m → i ≤ j+m → point D e j ∈ Y := by
    induction m with
    | zero =>
      intro j _ q v
      rwa [show j = i by omega]
    | succ m ih =>
      intro j r q v
      rcases lt_trichotomy j i with o|rfl|o
      · have g := ih (j+1) (by omega) (by omega) (by omega)
        simpa using (force D h (by omega) (by omega) g).1
      · exact a
      have g := ih (j-1) (by omega) (by omega) (by omega)
      simpa only [show j-1+1 = j by omega] using (force D h (by omega) (by omega) g).2
  intro j t
  exact b (D.span e) j t (by omega) (by omega)

variable [Fintype E]

def active (Y : Finset (B ⊕ E × ℕ)) : Finset E :=
  univ.filter fun e => ∃ i, 0 < i ∧ i < D.span e ∧ inr (e,i) ∈ Y

theorem whole (h : Supported (graph D) Y (inl z)) (b : e ∈ active D Y) :
    ∀ j ≤ D.span e, point D e j ∈ Y := by
  obtain ⟨_,i,l,u,v⟩ := mem_filter.mp b
  exact spread D h l u (by rwa [inside D l u])

theorem ends_active (h : Supported (graph D) Y (inl z)) :
    Ends D Y.toLeft (active D Y) := by
  intro e j
  have a := whole D h j
  simpa using And.intro (a 0 (by omega)) (a _ le_rfl)

#print axioms spread
#print axioms whole
#print axioms ends_active
end Bounds614.Subdivision
