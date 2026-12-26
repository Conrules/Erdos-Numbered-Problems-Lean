import ErdosGraph3.Directed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Erdős 112, neighbourhoods and independent sets

Use the underlying simple graph only for counting. Loops have no
effect and a pair carrying both arcs contributes one neighbour.
Every neighbourhood splits into two independent sets in the absence
of a transitive triangle.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s A B R : Finset V} {k : ℕ}

structure Limited (G : V → V → Prop) (k : ℕ) (s : Finset V) : Prop where
  free : ¬ Triangle G
  cap : ∀ t ⊆ s, Independent G t → #t ≤ k

def Touch (G : V → V → Prop) (x y : V) := x ≠ y ∧ (G x y ∨ G y x)

theorem Touch.symm {x y : V} (h : Touch G x y) : Touch G y x := ⟨h.1.symm,h.2.symm⟩

def rim (G : V → V → Prop) (x : V) (s : Finset V) := s.filter (Touch G x)

@[simp] theorem in_rim {x y : V} : y ∈ rim G x s ↔ y ∈ s ∧ Touch G x y :=
  mem_filter

theorem rim_sub (G : V → V → Prop) (x : V) (s : Finset V) : rim G x s ⊆ s :=
  filter_subset ..

def degree (G : V → V → Prop) (x : V) (s : Finset V) := #(rim G x s)
def edges (G : V → V → Prop) (R s : Finset V) := ∑ y ∈ R, degree G y s

theorem edges_union (G : V → V → Prop) (dis : Disjoint A B) (R : Finset V) :
    edges G R (A ∪ B) = edges G R A + edges G R B := by
  rw [edges,edges,edges,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  unfold degree rim
  rw [filter_union, card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))]

theorem independent_union (ia : Independent G A) (ib : Independent G B)
    (no : ∀ y ∈ B, ∀ x ∈ A, ¬ Touch G y x) : Independent G (A ∪ B) := by
  intro x hx y hy ne a
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact ia _ hx _ hy ne a
  · exact no _ hy _ hx ⟨ne.symm,Or.inr a⟩
  · exact no _ hx _ hy ⟨ne,Or.inl a⟩
  · exact ib _ hx _ hy ne a

theorem split_neighbours (nt : ¬ Triangle G) (x : V)
    (h : ∀ y ∈ s, Touch G x y) :
    ∃ A B : Finset V, A ∪ B = s ∧ Disjoint A B ∧ Independent G A ∧ Independent G B := by
  let A := s.filter (fun y => G x y)
  let B := s \ A
  have hb : ∀ y ∈ B, y ∈ s ∧ G y x := by
    intro y hy
    obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
    exact ⟨ys,(h _ ys).2.resolve_left (fun e => yn (mem_filter.mpr ⟨ys,e⟩))⟩
  refine ⟨A,B,?_,?_,?_,?_⟩
  · exact union_sdiff_of_subset (filter_subset ..)
  · exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  · intro y hy z hz yz e
    obtain ⟨ys,b⟩ := mem_filter.mp hy
    obtain ⟨zs,c⟩ := mem_filter.mp hz
    exact nt ⟨x,y,z,(h _ ys).1,yz,(h _ zs).1,b,e,c⟩
  · intro y hy z hz yz e
    obtain ⟨ys,b⟩ := hb y hy
    obtain ⟨zs,c⟩ := hb z hz
    exact nt ⟨y,z,x,yz,(h _ zs).1.symm,(h _ ys).1.symm,e,c,b⟩

theorem Limited.order (h : Limited G k s) : #s ≤ k*k + 2*k :=
  independent_limit G h.free k s h.cap

theorem Limited.degree_le (h : Limited G k s) (x : V) : degree G x s ≤ 2*k := by
  obtain ⟨A,B,e,t,ai,bi⟩ := split_neighbours (s := rim G x s) h.free x
    (fun _ hy => (in_rim.mp hy).2)
  have sub : A ∪ B ⊆ s := e ▸ rim_sub G x s
  have a := h.cap A (union_subset_iff.mp sub).1 ai
  have b := h.cap B (union_subset_iff.mp sub).2 bi
  rw [degree, ← e, card_union_of_disjoint t]
  omega

theorem Limited.enlarge (h : Limited G k s) (a : A ⊆ s) (b : B ⊆ s) (dis : Disjoint A B)
    (ia : Independent G A) (ib : Independent G B)
    (no : ∀ y ∈ B, ∀ x ∈ A, ¬ Touch G y x) : #A + #B ≤ k := by
  rw [← card_union_of_disjoint dis]
  exact h.cap _ (union_subset a b) (independent_union ia ib no)

end Bounds112
