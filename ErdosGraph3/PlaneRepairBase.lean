import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Blocking sets in uniform linear families (Erdős 1159)

We work with n-element blocks, at most n² of them, and
intersections of size at most one. In a projective plane
of order q the natural parameter n is q+1. All logarithms
are natural.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {r x y z : ℝ}

def hits (A : L → Finset P) (S : Finset P) (i : L) := (A i ∩ S).card

def Bounded (A : L → Finset P) (S : Finset P) (x : ℝ) :=
  ∀ i, (hits A S i : ℝ) ≤ x

def Meets (A : L → Finset P) (S : Finset P) (x : ℝ) :=
  (∀ i, 1 ≤ hits A S i) ∧ Bounded A S x

lemma hit_union (A : L → Finset P) (S T : Finset P) (i : L) :
    hits A (S ∪ T) i ≤ hits A S i + hits A T i := by
  unfold hits
  rw [inter_union_distrib_left]
  exact card_union_le _ _

lemma hit_mono (h : S ⊆ T) (i : L) : hits A S i ≤ hits A T i :=
  card_le_card (inter_subset_inter_left h)

lemma Bounded.weaken (h : Bounded A S x) (e : x ≤ y) : Bounded A S y :=
  fun i => (h i).trans e

lemma Meets.weaken (h : Meets A S x) (e : x ≤ y) : Meets A S y :=
  ⟨h.1,h.2.weaken e⟩

variable [Fintype L]

structure Family (A : L → Finset P) (n : ℕ) : Prop where
  pos : 0 < n
  uniform : ∀ i, (A i).card = n
  linear : ∀ ⦃i j⦄, i ≠ j → (A i ∩ A j).card ≤ 1
  count : Fintype.card L ≤ n^2

def missed (A : L → Finset P) (S : Finset P) :=
  univ.filter fun i => hits A S i = 0

theorem fill (h : Bounded A S x) (e : Bounded A T y)
    (u : ∀ i ∈ missed A S, 1 ≤ hits A T i) : Meets A (S ∪ T) (x+y) := by
  constructor
  · intro i
    by_cases b : hits A S i = 0
    · exact (u i (by simp [missed,b])).trans (hit_mono subset_union_right i)
    exact (Nat.one_le_iff_ne_zero.mpr b).trans (hit_mono subset_union_left i)
  intro i
  exact (show (hits A (S ∪ T) i : ℝ) ≤ hits A S i + hits A T i by
    exact_mod_cast hit_union A S T i).trans (add_le_add (h i) (e i))
#print axioms hit_union
#print axioms hit_mono
#print axioms fill
end Bounds1159
