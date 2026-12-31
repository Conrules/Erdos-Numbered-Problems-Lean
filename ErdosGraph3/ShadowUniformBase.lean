import ErdosGraph3.RainbowSquareBase
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős 1178, four edges in arbitrary uniformity

With r = h+2, every four distinct edges must cover at
least 4h+4 vertices. Two distinct edges that violate
linearity occupy at most 2h+2 vertices. The vertex sets
of two edge-disjoint violations must be disjoint.
-/

noncomputable section
namespace Bounds1178.Blocks
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)} {h n : ℕ}
  {e f g j D : Finset V} {i x y z u v w : V} {ε : ℝ}

structure Free (H : Finset (Finset V)) (h : ℕ) : Prop where
  size : ∀ ⦃e⦄, e ∈ H → #e = h+2
  wide : ∀ ⦃e f g j⦄, e ∈ H → f ∈ H → g ∈ H → j ∈ H →
    Separate e f g j → 4*h+4 ≤ #((e ∪ f) ∪ (g ∪ j))

def Linear (H : Finset (Finset V)) (h : ℕ) : Prop :=
  ∀ ⦃e f⦄, e ∈ H → f ∈ H → #(e ∪ f) ≤ 2*h+2 → e = f

def Near (h : ℕ) (e f : Finset V) : Prop := e ≠ f ∧ #(e ∪ f) ≤ 2*h+2

def Guard (H : Finset (Finset V)) (h : ℕ) (D : Finset V) : Prop :=
  ∀ ⦃e f⦄, e ∈ H → f ∈ H → Near h e f → e ∪ f ⊆ D

structure Shape (H : Finset (Finset V)) (h : ℕ) : Prop where
  size : ∀ ⦃e⦄, e ∈ H → #e = h+2

lemma Free.shape (a : Free H h) : Shape H h := ⟨a.size⟩

lemma Shape.mono (a : Shape H h) (b : F ⊆ H) : Shape F h :=
  ⟨fun _ t => a.size (b t)⟩

lemma Free.mono (a : Free H h) (b : F ⊆ H) : Free F h where
  size := fun _ t => a.size (b t)
  wide := fun _ _ _ _ p q r s => a.wide (b p) (b q) (b r) (b s)

lemma union_size (a : Free H h) (p : e ∈ H) (q : f ∈ H) (d : e ≠ f) :
    h+3 ≤ #(e ∪ f) := by
  by_contra! t
  have r : e = e ∪ f := eq_of_subset_of_card_le subset_union_left (by rw [a.size p]; omega)
  have s : f = e ∪ f := eq_of_subset_of_card_le subset_union_right (by rw [a.size q]; omega)
  exact d (r.trans s.symm)

lemma separate_bad (a : Free H h) (p : e ∈ H) (q : f ∈ H) (r : g ∈ H) (s : j ∈ H)
    (b : Near h e f) (c : Near h g j) (eg : e ≠ g) (ej : e ≠ j)
    (fg : f ≠ g) (fj : f ≠ j) : Disjoint (e ∪ f) (g ∪ j) := by
  rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
  have t := a.wide p q r s ⟨b.1,eg,ej,fg,fj,c.1⟩
  have w := card_union_add_card_inter (e ∪ f) (g ∪ j)
  have := b.2
  have := c.2
  omega

lemma Linear.unique (k : Linear H h) (a : Shape H h) (p : e ∈ H) (q : f ∈ H)
    (s : x ∈ e) (t : y ∈ e) (u : x ∈ f) (v : y ∈ f) (d : x ≠ y) : e = f := by
  have f2 : 1 < #(e ∩ f) := one_lt_card_iff.mpr
    ⟨x,y,mem_inter.mpr ⟨s,u⟩,mem_inter.mpr ⟨t,v⟩,d⟩
  have r := card_union_add_card_inter e f
  rw [a.size p,a.size q] at r
  exact k p q (by omega)

#print axioms Free.mono
#print axioms union_size
#print axioms separate_bad
#print axioms Linear.unique
end Bounds1178.Blocks
