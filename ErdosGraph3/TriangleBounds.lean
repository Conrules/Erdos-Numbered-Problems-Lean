import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Triangle forcing thresholds in Erdős problem 1011

We use the parameter convention of
https://www.erdosproblems.com/1011 and the predicate in
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1011.lean
The threshold is one more than the maximum edge count when a
triangle-free witness exists. We will count ordered adjacent pairs.
-/

namespace Bounds1011
open SimpleGraph Finset

def thresholds (r n : ℕ) : Set ℕ :=
  {m | ∀ G : SimpleGraph (Fin n),
    m ≤ G.edgeSet.ncard → r ≤ G.chromaticNumber → ¬ G.CliqueFree 3}

variable {V : Type} {k r m n : ℕ}

def Tri (G : SimpleGraph V) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False

def Proper (G : SimpleGraph V) {C : Type} (c : V → C) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → c x ≠ c y

def Needs (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ c : V → Fin k, ¬ Proper G c

theorem Needs.chromatic {G : SimpleGraph V} (h : Needs G k) :
    ((k + 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber := by
  rw [Nat.cast_add_one]
  by_contra! hlt
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp (Order.le_of_lt_add_one hlt)
  exact h c (fun _ _ he => c.valid he)

variable [Fintype V]

def size (P : V → Prop) [DecidablePred P] : ℕ := ∑ v, if P v then 1 else 0

def darts (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ x, ∑ y, if G.Adj x y then 1 else 0

theorem count_darts (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] :
    darts G = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  unfold degree neighborFinset neighborSet
  rw [sum_boole, Set.toFinset_ofPred, Nat.cast_id]

theorem threshold_lb (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V = n) (ht : Tri G) (hc : Needs G k)
    (hm : m ∈ thresholds (k+1) n) : darts G < 2*m := by
  classical
  let e := (Fintype.equivFinOfCardEq hn).symm
  let H := G.comap e
  let i : H ≃g G := ⟨e,Iff.rfl⟩
  have hh : H.CliqueFree 3 := by
    intro s hs
    obtain ⟨a,b,c,hab,hac,hbc,_⟩ := is3Clique_iff.mp hs
    exact ht (e a) (e b) (e c) hab hac hbc
  have hch := hc.chromatic.trans (chromaticNumber_mono_of_hom i.symm.toHom)
  have hE := i.card_edgeFinset_eq
  rw [count_darts, ← hE]
  by_contra! h
  apply hm H _ hch hh
  rw [← coe_edgeFinset, Set.ncard_coe_finset]
  omega

#print axioms threshold_lb
end Bounds1011
