import ErdosGraph3.RareSmall

/-!
# Moving to the neighbourhood without cross-conflicts

Every image of an exceptional vertex is a partner of x. Delete from B
that image and its red neighbours. This costs at most three sites per
exceptional vertex, independently of its target degree.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

theorem clear (sub : B ⊆ near G S x) (emb : Fits H G E (partners G S x)) :
    ∃ I ⊆ S, Fits H G E I ∧ ∃ C ⊆ B, #B ≤ #C + 3*#E ∧
      ∀ v ∈ C, ∀ i ∈ I, ¬clash G v i := by
  obtain ⟨f,fi,fm,fb⟩ := emb
  let I := E.image f
  have ip : I ⊆ partners G S x := by
    intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact fm u hu
  have b : B ⊆ near G univ x := sub.trans (near_mono G (subset_univ _) x)
  have few (i : V) (hi : i ∈ I) : deg G B i ≤ 2 :=
    (deg_mono G b i).trans (mem_filter.mp (ip hi)).2
  let Z := I ∪ I.biUnion (fun i => near G B i)
  have loss : #Z ≤ 3*#E := by
    calc
      _ ≤ #I + ∑ i ∈ I, deg G B i := (card_union_le _ _).trans (Nat.add_le_add_left
        card_biUnion_le _)
      _ ≤ #I + ∑ _i ∈ I, 2 := Nat.add_le_add_left (sum_le_sum few) _
      _ ≤ _ := by
        have h : #I ≤ #E := card_image_le
        rw [sum_const,smul_eq_mul]
        omega
  refine ⟨I,ip.trans (filter_subset _ _),⟨f,fi,fun y hy => mem_image_of_mem f hy,fb⟩,
    B \ Z,sdiff_subset,?_,?_⟩
  · have c : B ⊆ (B \ Z) ∪ Z := by
      intro v hv
      by_cases e : v ∈ Z
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hv,e⟩)
    exact (card_le_card c).trans ((card_union_le _ _).trans (Nat.add_le_add_left loss _))
  intro v hv i hi clash
  obtain ⟨vB,out⟩ := mem_sdiff.mp hv
  apply out
  rcases clash with e|e
  · exact mem_union_left _ (e.symm ▸ hi)
  exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_near.mpr ⟨vB,e.symm⟩⟩)

#print axioms clear
end Bounds567.Packing.Rare
