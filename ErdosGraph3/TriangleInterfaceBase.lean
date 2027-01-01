import ErdosGraph3.TrianglePotentialLocal

/-!
# Local substitutions with singleton and pair attachments

An outside vertex sees an independent set of at most two
old labels. Its new neighbours depend only on that set.
The projection condition asks for all but at most one
vertex of a new independent set to be recoverable on old
labels that are safe for every possible outside contact.

This studies a restricted approach to Erdős 544(i). Compare
the four-cycle substitution of Cinna Davis (December 2026),
https://itsdavis.com/solved-conjectures/results/erdos-544-ramsey-gaps/proof/.
The upper bound below concerns a class of rules, not the Ramsey gaps.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {X A B D I J M : Finset V} {Y P Q T U : Finset W}
  {a b c d e x y z i j k : V} {u v w r s : W} {F : Finset V → Finset W}

structure Legal (G : SimpleGraph V) (X A : Finset V) : Prop where
  sub : A ⊆ X
  ind : Gᶜ.IsClique (A : Set V)
  small : #A ≤ 2

def Secured (G : SimpleGraph V) (X : Finset V) (F : Finset V → Finset W)
    (P : Finset W) (x : V) : Prop :=
  ∀ A, Legal G X A → x ∈ A → ∃ v ∈ F A, v ∈ P

structure Rule (G : SimpleGraph V) (X : Finset V) (H : SimpleGraph W)
    (Y : Finset W) (F : Finset V → Finset W) : Prop where
  old : Limited G X 2
  fresh : Limited H Y 2
  subset : ∀ ⦃A⦄, Legal G X A → F A ⊆ Y
  independent : ∀ ⦃A⦄, Legal G X A → Hᶜ.IsClique (↑(F A) : Set W)
  separate : ∀ ⦃A B⦄, Legal G X A → Legal G X B → Disjoint A B → Disjoint (F A) (F B)
  project : ∀ ⦃P : Finset W⦄, P ⊆ Y → Hᶜ.IsClique (P : Set W) →
    ∃ I ⊆ X, Gᶜ.IsClique (I : Set V) ∧ #P ≤ #I+1 ∧
      ∀ x ∈ I, Secured G X F P x

abbrev cell (F : Finset V → Finset W) (x : V) := F {x}

def free (F : Finset V → Finset W) (X : Finset V) (Y : Finset W) :=
  Y \ X.biUnion (cell F)

def doubles (F : Finset V → Finset W) (X : Finset V) :=
  X.filter fun x => #(cell F x) = 2

lemma one (G : SimpleGraph V) (t : x ∈ X) : Legal G X {x} :=
  ⟨singleton_subset_iff.mpr t,by simp,by simp⟩

lemma two (a : x ∈ X) (b : y ∈ X) (p : ¬G.Adj x y) : Legal G X {x,y} := by
  refine ⟨insert_subset a (singleton_subset_iff.mpr b),?_,card_le_two⟩
  simp only [coe_insert,coe_singleton,SimpleGraph.isClique_pair]
  exact fun t => ⟨t,p⟩

lemma original (i : x ∈ doubles F X) : x ∈ X := (mem_filter.mp i).1
lemma size (i : x ∈ doubles F X) : #(cell F x) = 2 := (mem_filter.mp i).2

#print axioms one
#print axioms two
#print axioms original
#print axioms size
end Bounds544.Interface
