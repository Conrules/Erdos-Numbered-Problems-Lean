import ErdosGraph3.InducedJunctionCount

/-!
# A condition for identifying an internal vertex

It suffices to rule out a set of exactly k vertices using the specified
path, in addition to the basic size condition on the subdivision.
-/

noncomputable section
namespace Bounds614.Junction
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

open Subdivision
variable (D : Network B E)

def SafeAt (k : ℕ) (e : E) :=
  ∀ ⦃A P⦄, Ends D A P → P.Nonempty → #A ≤ #P →
    ∀ t : ℕ, t + #P = #A + total D P → k ≤ t ∧ (e ∈ P → k < t) ∧ t ≠ k+2

variable [Fintype B] [Fintype E]

theorem gap (a : SafeAt D k e) :
    Gap (graph D) (vertices D univ univ) (inr (e,1)) k := by
  intro Y v w f
  have h : Supported (graph D) Y (inl (D.src e)) := fun _ i =>
    le_add_left (f _ i)
  have t := recover D v h
  have c := ends_active D h
  have b := size_vertices D Y.toLeft (active D Y)
  have g := balance D c
  rw [←t] at b g
  have := h.dense
  have d : (active D Y).Nonempty := by
    by_contra q
    rw [not_nonempty_iff_eq_empty.mp q,total,sum_empty] at g
    have := card_pos.mpr w
    omega
  obtain ⟨r,m,q⟩ := a c d (by omega) _ b
  refine ⟨r,fun i => m ?_,q⟩
  rw [t] at i
  exact ((mem_right D).mp i).1

theorem share (a : SafeAt D k e) (b : Fintype.card E + 1 = Fintype.card B + r)
    (l : k + Fintype.card B + total D univ ≤ n + Fintype.card E) :
    Witness k n (target n k + r) := by
  have u : Ends D univ univ := fun _ _ => ⟨mem_univ _,mem_univ _⟩
  have t := size_vertices D univ univ
  rw [card_univ,card_univ] at t
  have j : inr (e,1) ∈ vertices D univ univ :=
    (mem_right D).mpr ⟨mem_univ _,by decide,D.large e⟩
  refine assemble (gap D a) j (by omega) ?_
  rw [balance D u]
  omega

#print axioms gap
#print axioms share
end Bounds614.Junction
