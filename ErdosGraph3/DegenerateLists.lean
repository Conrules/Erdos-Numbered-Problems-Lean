import ErdosGraph3.RootedGrow
import ErdosGraph3.SizeGeneral

/-!
# Candidate sets for a degenerate pattern

A vertex still to be embedded has a candidate set cut out
by its earlier neighbours. We keep an order bound depending
on their number, without deleting the used images from the
lists. Injectivity will be enforced at each choice.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}

def pool (G : SimpleGraph V) (D : Finset V) (C : SimpleGraph W) (S : Finset W)
    (e : V → W) (x : V) : Finset W :=
  S.filter fun v => ∀ y ∈ D, G.Adj x y → C.Adj v (e y)

lemma member : v ∈ pool G D C S e x ↔
    v ∈ S ∧ ∀ y ∈ D, G.Adj x y → C.Adj v (e y) := mem_filter

lemma pool_sub : pool G D C S e x ⊆ S := filter_subset _ _

lemma deg_add (i : x ∉ D) (h : G.Adj y x) :
    deg G (insert x D) y = deg G D y + 1 := by
  unfold deg Bounds567.near
  rw [filter_insert,if_pos h,card_insert_of_notMem (fun b => i (mem_filter.mp b).1)]

lemma deg_same (D : Finset V) (h : ¬G.Adj y x) :
    deg G (insert x D) y = deg G D y := by
  unfold deg Bounds567.near
  rw [filter_insert,if_neg h]

lemma pool_add {f : V → W} (h : G.Adj y x) (j : ∀ z ∈ D, f z = e z) :
    pool G (insert x D) C S f y = Bounds567.near C (pool G D C S e y) (f x) := by
  ext v
  rw [member,Bounds567.mem_near,member]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨a,fun z i t => (j z i) ▸ b z (mem_insert_of_mem i) t⟩,
      (b x (mem_insert_self _ _) h).symm⟩
  rintro ⟨⟨a,b⟩,l⟩
  refine ⟨a,fun z i t => ?_⟩
  rcases mem_insert.mp i with rfl|i
  · exact l.symm
  rw [j z i]
  exact b z i t

lemma pool_same {f : V → W} (h : ¬G.Adj y x) (j : ∀ z ∈ D, f z = e z) :
    pool G (insert x D) C S f y = pool G D C S e y := by
  ext v
  rw [member,member]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun z i t => (j z i) ▸ b z (mem_insert_of_mem i) t⟩
  rintro ⟨a,b⟩
  refine ⟨a,fun z i t => ?_⟩
  rcases mem_insert.mp i with rfl|i
  · exact (h t).elim
  rw [j z i]
  exact b z i t

#print axioms pool_sub
#print axioms deg_add
#print axioms deg_same
#print axioms pool_add
#print axioms pool_same
end Bounds545.Sparse
