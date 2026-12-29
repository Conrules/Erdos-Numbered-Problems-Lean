import ErdosGraph3.SevenRowsSplit

/-!
# The only K₂,₃-free bipartite option at (7,9)

Each pair of rows has total degree at most six. At nine edges,
all three degrees must be three. The three omitted columns are
different, forcing Q₃ with one vertex deleted.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares Bounds766.FieldGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {J : SimpleGraph W}
  {A B S T : Finset V} {a b c d u v w x y z : V} {n k l m : ℕ}

lemma omit_one (q : #B = 4) (p : ns G a ⊆ B) (e : D G a = 3) :
    ∃ u ∈ B, ns G a = B.erase u := by
  unfold D at e
  obtain ⟨u,h,t⟩ := exists_mem_notMem_of_card_lt_card (show #(ns G a) < #B by omega)
  refine ⟨u,h,eq_of_subset_of_card_le (fun z hz => mem_erase.mpr ⟨?_,p hz⟩) ?_⟩
  · rintro rfl
    exact t hz
  rw [card_erase_of_mem h,q,e]

lemma omit_ne (s : Sparse G) (ab : a ≠ b) (d : D G a = 3)
    (pa : ns G a = B.erase u) (pb : ns G b = B.erase v) : u ≠ v := by
  rintro rfl
  have e := s ab
  rw [joint,pb,← pa,inter_self] at e
  unfold D at d
  omega

lemma Rows.regular (r : Rows G B a b c) (s : Sparse G) (e : 9 ≤ G.edgeSet.ncard) :
    D G a = 3 ∧ D G b = 3 ∧ D G c = 3 := by
  obtain ⟨q,⟨f,g,h⟩,_,⟨i,j,k⟩,size⟩ := r
  have u := (bounds_pair i j).trans (Nat.add_le_add_left (s f) _)
  have v := (bounds_pair i k).trans (Nat.add_le_add_left (s g) _)
  have w := (bounds_pair j k).trans (Nat.add_le_add_left (s h) _)
  omega

lemma omitted_edge (p : ns G a = B.erase u) (vB : v ∈ B) (ne : v ≠ u) : G.Adj a v :=
  mem_ns.mp (p.symm ▸ (mem_erase.mpr ⟨ne,vB⟩ : v ∈ B.erase u))

theorem Rows.punctured (r : Rows G B a b c) (s : Sparse G) (e : 9 ≤ G.edgeSet.ncard) :
    corner ⊑ G := by
  obtain ⟨da,db,dc⟩ := r.regular s e
  obtain ⟨q,t,⟨aB,bB,cB⟩,⟨i,j,k⟩,_⟩ := r
  obtain ⟨w,hw,pa⟩ := omit_one q i da
  obtain ⟨v,hv,pb⟩ := omit_one q j db
  obtain ⟨u,hu,pc⟩ := omit_one q k dc
  have wv := omit_ne s t.1 da pa pb
  have wu := omit_ne s t.2.1 da pa pc
  have vu := omit_ne s t.2.2 db pb pc
  have less : #({u,v,w} : Finset V) < #B := by
    simp [q,vu.symm,wu.symm,wv.symm]
  obtain ⟨x,hx,none⟩ := exists_mem_notMem_of_card_lt_card less
  simp only [mem_insert,mem_singleton,not_or] at none
  exact corner_copy (omitted_edge pa hx none.2.2).symm (omitted_edge pb hx none.2.1).symm
    (omitted_edge pc hx none.1).symm t ⟨vu.symm,wu.symm,wv.symm⟩ (Ne.symm none.1)
    (Ne.symm none.2.1) (Ne.symm none.2.2)
    (mem_joint.mpr ⟨omitted_edge pa hu wu.symm, omitted_edge pb hu vu.symm⟩)
    (mem_joint.mpr ⟨omitted_edge pa hv wv.symm, omitted_edge pc hv vu⟩)
    (mem_joint.mpr ⟨omitted_edge pb hw wv, omitted_edge pc hw wu⟩)
    (ne_of_mem_of_not_mem hu cB) (ne_of_mem_of_not_mem hv bB) (ne_of_mem_of_not_mem hw aB)

theorem punctured_of_sparse (sz : Fintype.card V = 7) (s : Sparse G)
    (p : G.IsBipartite) (e : 9 ≤ G.edgeSet.ncard) : corner ⊑ G := by
  obtain ⟨_,_,_,_,r⟩ := rows_of_seven sz (fun _ _ ne => (s ne).trans (by decide)) p e
  exact r.punctured s e

#print axioms Rows.regular
#print axioms punctured_of_sparse
end Bounds766.Seven
