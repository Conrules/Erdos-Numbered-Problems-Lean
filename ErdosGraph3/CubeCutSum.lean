import ErdosGraph3.CubeRootLoss

/-!
# A square-root bias bound under two-sided symmetry

The shorter side has each possible size at most twice. The
fluctuation losses therefore telescope, and the only other
terms have bounded total cost independent of the dimension.
The estimate is hereditary in the set of directions.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I J : Finset V} {i j : V}

theorem pre_card_lt (hi : i ∈ I) (lt : i < j) : (pre I i).card < (pre I j).card := by
  refine card_lt_card ⟨?_,fun e => ?_⟩
  · intro x hx
    exact mem_pre.mpr ⟨(mem_pre.mp hx).1,(mem_pre.mp hx).2.trans lt⟩
  · exact (mem_pre.mp (e (mem_pre.mpr ⟨hi,lt⟩))).2.false

theorem post_card_lt (hj : j ∈ I) (lt : i < j) : (post I j).card < (post I i).card := by
  refine card_lt_card ⟨?_,fun e => ?_⟩
  · intro x hx
    exact mem_post.mpr ⟨(mem_post.mp hx).1,lt.trans (mem_post.mp hx).2⟩
  · exact (mem_post.mp (e (mem_post.mpr ⟨hj,lt⟩))).2.false

theorem width_lt (hi : i ∈ I) : width I i < (I.card+1)/2 := by
  have e : pre I i ∪ post I i = I.erase i := by
    ext x
    simp only [mem_union,mem_pre,mem_post,mem_erase]
    exact ⟨fun z => z.elim (fun w => ⟨w.2.ne,w.1⟩) (fun w => ⟨w.2.ne',w.1⟩),
      fun z => z.1.lt_or_gt.elim (fun t => .inl ⟨z.2,t⟩) (fun t => .inr ⟨z.2,t⟩)⟩
  have t := card_union_of_disjoint (pre_post I i)
  rw [e,card_erase_of_mem hi] at t
  have n := card_pos.mpr (show I.Nonempty from ⟨_,hi⟩)
  unfold width
  omega

theorem width_half (u : J ⊆ I) (g : Set.InjOn (width I) ↑J) :
    (∑ i ∈ J, rootLoss (width I i)) ≤ Real.sqrt I.card := by
  have z : J.image (width I) ⊆ range ((I.card+1)/2) := by
    intro s hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem_range.mpr (width_lt (u hi))
  rw [← sum_image g]
  have e := sum_le_sum_of_subset_of_nonneg (f := rootLoss) z
    (fun s _ _ => rootLoss_nn s)
  rw [rootLoss_sum] at e
  refine e.trans (Real.sqrt_le_sqrt (sub_le_iff_le_add.mpr ?_))
  exact_mod_cast (show 2*((I.card+1)/2) ≤ I.card+1 by omega)

theorem width_sum (I : Finset V) :
    (∑ i ∈ I, rootLoss (width I i)) ≤ 2 * Real.sqrt I.card := by
  let p (i : V) := (pre I i).card ≤ (post I i).card
  have l : Set.InjOn (width I) ↑(I.filter p) := by
    intro i hi j hj e
    obtain ⟨u,a⟩ := mem_filter.mp hi
    obtain ⟨v,b⟩ := mem_filter.mp hj
    rw [width,width,min_eq_left a,min_eq_left b] at e
    exact le_antisymm (le_of_not_gt fun t => (pre_card_lt v t).ne e.symm)
      (le_of_not_gt fun t => (pre_card_lt u t).ne e)
  have r : Set.InjOn (width I) ↑(I.filter fun i => ¬p i) := by
    intro i hi j hj e
    obtain ⟨u,a⟩ := mem_filter.mp hi
    obtain ⟨v,b⟩ := mem_filter.mp hj
    rw [width,width,min_eq_right (le_of_not_ge a),min_eq_right (le_of_not_ge b)] at e
    exact le_antisymm (le_of_not_gt fun t => (post_card_lt u t).ne e)
      (le_of_not_gt fun t => (post_card_lt v t).ne e.symm)
  rw [← sum_filter_add_sum_filter_not I p,two_mul]
  exact add_le_add (width_half (filter_subset _ _) l) (width_half (filter_subset _ _) r)

variable [Fintype V] {f : Rules V}

theorem cut_sum (h : SideSymmetric I f) (q : SquareFree I f) (c : Blind I f) :
    (∑ i ∈ I, bias f i) ≤ 2 * Real.sqrt I.card + 6 := by
  have e := sum_le_sum (s := I) (fun _ hi => direction_loss h q c hi)
  rw [sum_add_distrib] at e
  exact e.trans ((add_le_add (total_toll h) (width_sum I)).trans_eq (add_comm _ _))

theorem cut_subsum (h : SideSymmetric I f) (q : SquareFree I f) (c : Blind I f)
    (u : J ⊆ I) :
    (∑ i ∈ J, bias f i) ≤ 2 * Real.sqrt J.card + 6 :=
  cut_sum (fun i hi a ha b hb => h i (u hi) a (u ha) b (u hb))
    (fun i hi j hj => q i (u hi) j (u hj)) (fun i hi => c i (u hi))

theorem cut_positive (h : SideSymmetric I f) (q : SquareFree I f) (c : Blind I f) :
    (∑ i ∈ I, max (bias f i) 0) ≤ 2 * Real.sqrt I.card + 6 := by
  let p (i : V) := 0 < bias f i
  have e (i : V) : max (bias f i) 0 = if p i then bias f i else 0 := by
    by_cases t : p i
    · rw [if_pos t,max_eq_left (le_of_lt t)]
    · rw [if_neg t,max_eq_right (le_of_not_gt t)]
  simp only [e,← sum_filter]
  refine (cut_subsum h q c (filter_subset p I)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
    exact_mod_cast card_le_card (filter_subset p I))) (by norm_num)) le_rfl

#print axioms width_sum
#print axioms cut_sum
#print axioms cut_positive
end Bounds86
