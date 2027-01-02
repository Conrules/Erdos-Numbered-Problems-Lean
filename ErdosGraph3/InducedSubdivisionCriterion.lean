import ErdosGraph3.InducedSubdivisionSpread

/-!
# A finite criterion on the unsubdivided network

A supported subset is determined by its chosen branches and paths.
Its active paths must be at least as numerous as the chosen branches.
Checking the corresponding size gap is sufficient for the construction.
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

def Safe (k : ℕ) :=
  ∀ ⦃A P⦄, Ends D A P → P.Nonempty → #A ≤ #P →
    ∀ t : ℕ, t + #P = #A + total D P → k ≤ t ∧ t ≠ k+2

variable [Fintype B] [Fintype E]

lemma recover (v : Y ⊆ vertices D univ univ) (h : Supported (graph D) Y (inl z)) :
    Y = vertices D Y.toLeft (active D Y) := by
  ext (x | ⟨e,i⟩)
  · simp
  rw [mem_right]
  constructor
  · intro a
    obtain ⟨_,l,u⟩ := (mem_right D).mp (v a)
    exact ⟨mem_filter.mpr ⟨mem_univ _,i,l,u,a⟩,l,u⟩
  rintro ⟨b,l,u⟩
  rw [←inside D l u]
  exact whole D h b _ u.le

theorem exterior (a : Safe D k) (z : B) :
    Exterior (graph D) (vertices D univ univ) (inl z) k := by
  intro Y v w h
  have t := recover D v h
  have c := ends_active D h
  have b := size_vertices D Y.toLeft (active D Y)
  have g := balance D c
  rw [←t] at b g
  have := h.dense
  have e : (active D Y).Nonempty := by
    by_contra q
    rw [not_nonempty_iff_eq_empty.mp q,total,sum_empty] at g
    have := card_pos.mpr w
    omega
  exact a c e (by omega) _ b

theorem build (a : Safe D k) (z : B) (b : Fintype.card E + 1 = Fintype.card B + r)
    (l : k+1 + Fintype.card B + total D univ ≤ n + Fintype.card E) :
    Witness k n (target n k + r) := by
  have u : Ends D univ univ := fun _ _ => ⟨mem_univ _,mem_univ _⟩
  have t := size_vertices D univ univ
  rw [card_univ,card_univ] at t
  refine Assembly.attach (exterior D a z) ((mem_left D).mpr (mem_univ _)) (by omega) ?_
  rw [balance D u]
  omega

#print axioms recover
#print axioms exterior
#print axioms build
end Bounds614.Subdivision
