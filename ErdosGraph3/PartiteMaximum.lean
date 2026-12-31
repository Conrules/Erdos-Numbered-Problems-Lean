import ErdosGraph3.PartitePrepend

/-!
# The exact finite maximum and the first step

In uniformity one any r singletons already give the forbidden
hypergraph. This will be the initial value in the moment
recurrence.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


theorem le_box {A : Finset (Finset (Fin n))} (w : Uniform A t) (h : ¬ContainsBox A t r) :
    #A ≤ boxNumber n t r := by
  apply Finset.le_sup (f := card)
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,h⟩
  exact fun _ i => mem_powersetCard.mpr ⟨subset_univ _,w i⟩

theorem achieves (n t : ℕ) (p : 0 < r) :
    ∃ A : Finset (Finset (Fin n)), Uniform A t ∧ ¬ContainsBox A t r ∧
      #A = boxNumber n t r := by
  let Z := (allEdges n t).powerset.filter (fun A => ¬ContainsBox A t r)
  have i : ∅ ∈ Z := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩
    rintro ⟨f,h⟩
    exact notMem_empty _ (h (fun _ => ⟨0,p⟩))
  obtain ⟨A,m,j⟩ := exists_mem_eq_sup Z ⟨_,i⟩ card
  obtain ⟨b,h⟩ := mem_filter.mp m
  exact ⟨A,(all_uniform n t).sub (mem_powerset.mp b),h,j.symm⟩

lemma one [Fintype V] (w : Uniform H 1) (h : ¬ContainsBox H 1 r) : #H < r := by
  by_contra! m
  have z : H ⊆ (ground H).powersetCard 1 := fun _ i =>
    mem_powersetCard.mpr ⟨member i,w i⟩
  have a := m.trans (card_le_card z)
  rw [card_powersetCard,Nat.choose_one_right] at a
  obtain ⟨D,b,i⟩ := exists_subset_card_eq a
  apply h
  apply extend_box i
  let f : Fin 0 × Fin r ↪ V :=
    ⟨fun x => Fin.elim0 x.1,fun x => Fin.elim0 x.1⟩
  refine ⟨f,fun y => ?_⟩
  have j : transversal f y = ∅ := by simp [transversal]
  rw [j]
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨empty_subset _,rfl⟩,?_⟩
  intro x l
  obtain ⟨e,k,o⟩ := mem_biUnion.mp (b l)
  have t : insert x (∅ : Finset V) = e := eq_of_subset_of_card_le
    (insert_subset o (empty_subset _)) (by rw [w k]; simp)
  exact mem_filter.mpr ⟨mem_univ _,in_link.mpr ⟨notMem_empty _,t.symm ▸ k⟩⟩

theorem start (n : ℕ) (p : 0 < r) : boxNumber n 1 r ≤ r-1 := by
  obtain ⟨A,w,h,j⟩ := achieves n 1 p
  have := one w h
  omega

#print axioms le_box
#print axioms achieves
#print axioms one
#print axioms start
end Bounds1158
