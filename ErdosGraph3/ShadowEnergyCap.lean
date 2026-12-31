import ErdosGraph3.ShadowEnergyGain
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Recording disjoint corrections without an explicit partition

The cap permits arbitrary coefficients outside the columns
already used. A new correction splits each test row set
into two parts. The additive error therefore doubles.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

def Uniform (G : SimpleGraph V) (h κ : ℕ) (ρ L : ℝ) : Prop :=
  ∀ (D : Finset V) (v : V → ℝ), ∑ x ∈ D, score G h κ v x ≤ ρ*order V*mass D + L

def Cap (G : SimpleGraph V) (h κ : ℕ) (ρ L : ℝ) (u : V → ℝ) (C : Finset V)
    (w : V → ℝ) : Prop :=
  ∀ (D : Finset V) (v : V → ℝ), (∀ y ∈ C, v y = u y) →
    ∑ x ∈ D, (score G h κ v x + w x) ≤ ρ*order V*mass D + L

lemma Uniform.start (p : Uniform G h κ ρ L) (u : V → ℝ) :
    Cap G h κ ρ L u ∅ (fun _ => 0) := by
  intro D v _
  simpa using p D v

def addGain (G : SimpleGraph V) (h κ : ℕ) (u v w : V → ℝ) (r : ℝ) (S : Finset V)
    (x : V) := w x + if x ∈ S then gain G h κ u v r x else 0

lemma addGain_sum (a : S ⊆ A) : ∑ x ∈ A, addGain G h κ u v w r S x =
    (∑ x ∈ A, w x) + ∑ x ∈ S, gain G h κ u v r x := by
  have d : A.filter (fun x => x ∈ S) = S := by
    ext x
    exact mem_filter.trans ⟨fun t => t.2,fun t => ⟨a t,t⟩⟩
  rw [show (fun x => addGain G h κ u v w r S x) =
      fun x => w x + if x ∈ S then gain G h κ u v r x else 0 from rfl,
    sum_add_distrib,← sum_filter,d]

lemma Cap.extend (p : Cap G h κ ρ L u C w) (d : Disjoint T C)
    (f : ∀ y ∉ T, v y = 0) (S : Finset V) (r : ℝ) :
    Cap G h κ ρ (2*L) u (C ∪ T) (addGain G h κ u v w r S) := by
  intro D a m
  have c (y : V) (t : y ∈ C) : a y = u y := m y (mem_union_left _ t)
  have k (y : V) (t : y ∈ C) : changeBy a v r y = u y := by
    have q : y ∉ T := fun g => disjoint_left.mp d g t
    simp [changeBy,c y t,f y q]
  have j (y : V) (t : v y ≠ 0) : a y = u y :=
    m y (mem_union_right _ (by_contra fun q => t (f y q)))
  rw [← sum_inter_add_sum_sdiff D S]
  have A := p (D ∩ S) (changeBy a v r) k
  have Z := p (D \ S) a c
  refine le_trans ?_ ((add_le_add A Z).trans ?_)
  · apply le_of_eq
    congr 1
    · refine sum_congr rfl fun x g => ?_
      rw [addGain,if_pos (mem_inter.mp g).2,← gain_same j,gain]
      ring
    · exact sum_congr rfl fun x g => by rw [addGain,if_neg (mem_sdiff.mp g).2,add_zero]
  · have b : mass (D ∩ S) + mass (D \ S) = mass D := by
      exact_mod_cast card_inter_add_card_sdiff D S
    rw [← b]
    exact le_of_eq (by ring)

#print axioms Uniform.start
#print axioms addGain_sum
#print axioms Cap.extend
end Bounds1178.Energy
