import ErdosGraph3.LocalGirthUnique

/-!
# A branch described by small vertex sets

A short path can be encoded by a small set spanning all but
one of its own size in edges. The local forest condition prevents
the penultimate vertex from reappearing when branches grow.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

/-- Endpoints reached from y on the side away from x, described
by a set of at most k+1 vertices spanning at least |A|−1 edges. -/
def branch (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x y : V) :=
  S.filter fun z => ∃ A ⊆ S, Spans G A ∧ #A ≤ k+1 ∧ x ∉ A ∧ y ∈ A ∧ z ∈ A

lemma mem_branch : z ∈ branch G S k x y ↔
    ∃ A ⊆ S, Spans G A ∧ #A ≤ k+1 ∧ x ∉ A ∧ y ∈ A ∧ z ∈ A :=
  ⟨fun h => (mem_filter.mp h).2,fun ⟨A,a,b,c,d,e,f⟩ =>
    mem_filter.mpr ⟨a f,A,a,b,c,d,e,f⟩⟩

lemma branch_sub (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x y : V) :
    branch G S k x y ⊆ S := filter_subset _ _

lemma branch_head (j : y ∈ S) (e : G.Adj x y) (k : ℕ) :
    y ∈ branch G S k x y := by
  refine mem_branch.mpr ⟨{y},singleton_subset_iff.mpr j,?_,by simp,by simp [e.ne],by simp,by simp⟩
  simp [Spans]

lemma branch_tail (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x y : V) :
    x ∉ branch G S k x y := by
  intro i
  obtain ⟨_,_,_,_,j,_,h⟩ := mem_branch.mp i
  exact j h

lemma branch_step (s : Sparse G S p) (a : k+2 ≤ p) (e : G.Adj x y)
    (j : y ∈ S) (b : z ∈ (near G S y).erase x) :
    branch G S k y z ⊆ branch G S (k+1) x y := by
  intro w h
  obtain ⟨A,u,v,l,r,i,t⟩ := mem_branch.mp h
  have f := (mem_near.mp (mem_erase.mp b).2).2
  have g : x ∉ A := fun d =>
    (mem_erase.mp b).1 (s.unique v u (by omega) j r i d f e.symm)
  exact mem_branch.mpr ⟨insert y A,insert_subset j u,v.grow i r f,
    by rw [card_insert_of_notMem r];omega,by simp [e.ne,g],mem_insert_self _ _,
    mem_insert_of_mem t⟩
#print axioms branch_head
#print axioms branch_tail
#print axioms branch_step
end Bounds667.Growth
