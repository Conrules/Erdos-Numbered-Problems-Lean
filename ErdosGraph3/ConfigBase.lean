import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős 1157: configuration extremal numbers

The parameters of ex(n,r,v,s) are the order, uniformity,
number of forbidden vertices and number of forbidden edges.
The predicate Contains uses an exact v-set, as in
FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean.
For n ≥ v this is equivalent to testing the union of every
s-edge subfamily. We keep the convention for n < v as well.
-/

noncomputable section
namespace Bounds1157
open Finset Filter
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}

abbrev ground (H : Finset (Finset V)) := H.biUnion id

def Uniform (H : Finset (Finset V)) (r : ℕ) : Prop :=
  ∀ ⦃e⦄, e ∈ H → #e = r

lemma Uniform.sub (a : Uniform H r) (p : F ⊆ H) : Uniform F r :=
  fun _ m => a (p m)

def Avoid (H : Finset (Finset V)) (v s : ℕ) : Prop :=
  ∀ ⦃F⦄, F ⊆ H → #F = s → v < #(ground F)

lemma Avoid.sub (a : Avoid H v s) (p : F ⊆ H) : Avoid F v s :=
  fun _ b => a (b.trans p)

def Contains (H : Finset (Finset V)) (v s : ℕ) : Prop :=
  ∃ D : Finset V, #D = v ∧ s ≤ #(H.filter (fun e => e ⊆ D))

def allEdges (n r : ℕ) := (univ : Finset (Fin n)).powersetCard r

def ex (n r v s : ℕ) : ℕ :=
  ((allEdges n r).powerset.filter (fun H => ¬Contains H v s)).sup card

lemma member (p : e ∈ F) : e ⊆ ground F := fun _ q => mem_biUnion.mpr ⟨e,p,q⟩

lemma ground_sub (s : F ⊆ H) : ground F ⊆ ground H := by
  intro x b
  obtain ⟨e,p,q⟩ := mem_biUnion.mp b
  exact member (s p) q

lemma ground_insert : ground (insert e F) = ground F ∪ e := by
  rw [ground,biUnion_insert,id_eq,union_comm]

lemma ground_union (F G : Finset (Finset V)) :
    ground (F ∪ G) = ground F ∪ ground G := union_biUnion

lemma Avoid.not_contains (a : Avoid H v s) : ¬Contains H v s := by
  rintro ⟨D,q,p⟩
  obtain ⟨F,b,c⟩ := exists_subset_card_eq p
  have t : ground F ⊆ D := by
    intro x m
    obtain ⟨e,i,j⟩ := mem_biUnion.mp m
    exact (mem_filter.mp (b i)).2 j
  exact (a (b.trans (filter_subset _ _)) c).not_ge ((card_le_card t).trans q.le)

lemma avoid_of_not [Fintype V] (p : v ≤ Fintype.card V) (a : ¬Contains H v s) :
    Avoid H v s := by
  intro F b c
  by_contra! i
  obtain ⟨D,u,_,y⟩ := exists_subsuperset_card_eq (subset_univ _) i (by simpa using p)
  refine a ⟨D,y,c.ge.trans (card_le_card ?_)⟩
  intro e m
  exact mem_filter.mpr ⟨b m,(member m).trans u⟩

#print axioms Avoid.not_contains
#print axioms avoid_of_not
end Bounds1157
