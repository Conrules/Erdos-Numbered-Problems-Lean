import ErdosGraph3.CubeHostCompletion

/-!
# Activating a triple fibre by its common neighbours

Keep track of the base vertices whose fibres contain
a common neighbour of a triple. Three choices on both
sides of a nearly full block suffice to choose disjoint
extensions. These choices need not be consistent between
different blocks.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {V U : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V}
  {f : V → U} {i j k l : U} {a b c x y z : V}

variable [Fintype U] {S : Finset U} {R : U → U → Prop}
  {n q d : ℕ}

def part (f : V → U) (i : U) := univ.filter (fun x => f x = i)

omit [Fintype U] in
@[simp] lemma mem_part : x ∈ part f i ↔ f x = i := by simp [part]

def witnesses (G : SimpleGraph V) (f : V → U) (i : U) : Finset U :=
  univ.filter (fun j => ∃ y, f y = j ∧ ∀ x ∈ part f i, G.Adj y x)

lemma mem_witnesses :
    j ∈ witnesses G f i ↔ ∃ y, f y = j ∧ ∀ x ∈ part f i, G.Adj y x := by
  simp [witnesses]

lemma different (h : j ∈ witnesses G f i) : j ≠ i := by
  obtain ⟨x,e,a⟩ := mem_witnesses.mp h
  exact fun g => (a x (mem_part.mpr (e.trans g))).ne rfl

omit [Fintype U] in
lemma exclude (h : i ≠ j) : Disjoint (part f i) (part f j) :=
  disjoint_left.mpr fun _ a b => h ((mem_part.mp a).symm.trans (mem_part.mp b))

def block (G : SimpleGraph V) (f : V → U) (i j : U) := arcs G (part f i) (part f j)

omit [Fintype U] in
lemma swap_block (G : SimpleGraph V) (f : V → U) (i j : U) :
    block G f i j = block G f j i := arcs_flip ..

lemma active_block (no : ¬Q3 ⊑ G) (ij : i ≠ j)
    (r : #(part f i) = 3) (s : #(part f j) = 3)
    (a : 2 < #(witnesses G f i)) (b : 2 < #(witnesses G f j)) :
    block G f i j ≤ 7 := by
  obtain ⟨k,hk,g⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,j} : Finset U) < #(witnesses G f i) from card_le_two.trans_lt a)
  obtain ⟨l,hl,e⟩ := exists_mem_notMem_of_card_lt_card
    (show #({i,k} : Finset U) < #(witnesses G f j) from card_le_two.trans_lt b)
  obtain ⟨v,vk,t⟩ := mem_witnesses.mp hk
  obtain ⟨u,ul,p⟩ := mem_witnesses.mp hl
  simp only [mem_insert,mem_singleton,not_or] at g e
  by_contra! big
  apply no
  exact complete_block (exclude ij) r s big p t
    (fun w => e.1 (ul.symm.trans (mem_part.mp w)))
    (fun w => g.2 (vk.symm.trans (mem_part.mp w)))
    (fun z => e.2 (ul.symm.trans ((congrArg f z).trans vk)))

#print axioms different
#print axioms active_block
end Bounds576.Host
