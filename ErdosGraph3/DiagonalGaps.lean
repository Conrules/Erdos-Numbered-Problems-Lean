import ErdosGraph3.DiagonalRows

/-!
# The three holes form a matching

The lower bound on the row degrees makes projection to
the first coordinate injective on missing pairs. The same
lemma on the reversed partition handles the second one.
-/

noncomputable section
namespace Bounds766.Diagonal
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven Bounds766.Brown
open Bounds766.Growth Bounds766.Sampling
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {A B U W : Finset V} {a b c d x y : V}
  {n m k p : ℕ}
def gaps (G : SimpleGraph V) (A B : Finset V) := (A ×ˢ B) \ Join.box G A B

lemma gap_iff {u : V × V} :
    u ∈ gaps G A B ↔ u.1 ∈ A ∧ u.2 ∈ B ∧ ¬G.Adj u.1 u.2 := by
  simp only [gaps,mem_sdiff,mem_product,Join.mem_box]
  tauto

lemma gap_flip {u : V × V} (h : u ∈ gaps G A B) : u.swap ∈ gaps G B A :=
  gap_iff.mpr ⟨(gap_iff.mp h).2.1,(gap_iff.mp h).1,fun e => (gap_iff.mp h).2.2 e.symm⟩

lemma complete_list (s : #A = 4) (f : Fin 3 → V) (i : Function.Injective f)
    (q : ∀ z, f z ∈ A) :
    ∃ g : Fin 4 ↪ V, (∀ z, g z ∈ A) ∧ ∀ z, g z.succ = f z := by
  have c : #(univ.image f) < #A := by
    rw [s,card_image_of_injective _ i,card_univ,Fintype.card_fin]
    decide
  obtain ⟨x,a,b⟩ := exists_mem_notMem_of_card_lt_card c
  let j : Fin 3 ↪ V := ⟨f,i⟩
  have h : x ∉ Set.range j := by
    rintro ⟨y,rfl⟩
    exact b (mem_image_of_mem _ (mem_univ y))
  refine ⟨Fin.Embedding.cons j h,?_,fun _ => rfl⟩
  intro z
  refine Fin.cases ?_ (fun k => ?_) z
  · exact a
  exact q k

variable [Fintype V]

lemma gap_size (s : Join.Parts G A B) (e : G.edgeSet.ncard = 13)
    (u : #A = 4) (v : #B = 4) : #(gaps G A B) = 3 := by
  have h : Join.box G A B ⊆ A ×ˢ B := filter_subset ..
  rw [gaps,card_sdiff_of_subset h,Join.box_size s,card_product,u,v,e]

lemma gap_inj (s : Join.Parts G A B) (g : No33 G) (e : G.edgeSet.ncard = 13)
    (u : #A = 4) (v : #B = 4) {z w : V × V}
    (a : z ∈ gaps G A B) (b : w ∈ gaps G A B) (f : z.1 = w.1) : z = w := by
  obtain ⟨i,j,p⟩ := gap_iff.mp a
  obtain ⟨_,k,q⟩ := gap_iff.mp b
  have h := row_floor s g e u v i
  have d : #(B \ ns G z.1) ≤ 1 := by
    rw [card_sdiff_of_subset (neighbours s i),v]
    unfold D at h
    omega
  exact Prod.ext f (card_le_one.mp d _ (mem_sdiff.mpr ⟨j,fun t => p (mem_ns.mp t)⟩)
    _ (mem_sdiff.mpr ⟨k,fun t => q (f ▸ mem_ns.mp t)⟩))

#print axioms complete_list
#print axioms gap_size
#print axioms gap_inj
end Bounds766.Diagonal
