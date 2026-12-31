import ErdosGraph3.ShadowTrimPrune
import Mathlib.Combinatorics.Hall.Finite

/-!
# Splitting the load between the two endpoints

Orient a finite multigraph of maximum degree at most 2d
so that at most d edges point to each vertex. Match each
edge to one of the d slots at one of its endpoints.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {ι α : Type} [Finite ι] {M : ι → Finset α} {d : ℕ}

omit [Finite ι] in
lemma hall_count [DecidableEq α] (p : 0 < d) (q : ∀ t, #(M t) = d)
    (r : ∀ s : Finset ι, ∀ x, #(s.filter (fun t => x ∈ M t)) ≤ d)
    (s : Finset ι) : #s ≤ #(s.biUnion M) := by
  let U := s.biUnion M
  have h : ∀ t ∈ s, #(M t) = ∑ x ∈ U, if x ∈ M t then 1 else 0 := by
    intro t a
    rw [← sum_filter]
    have e : U.filter (fun x => x ∈ M t) = M t := by
      ext x
      exact mem_filter.trans ⟨fun b => b.2,fun b => ⟨mem_biUnion.mpr ⟨t,a,b⟩,b⟩⟩
    simp [e]
  apply le_of_mul_le_mul_right _ p
  calc
    #s*d = ∑ t ∈ s, #(M t) := by simp [q]
    _ = ∑ t ∈ s, ∑ x ∈ U, if x ∈ M t then 1 else 0 := sum_congr rfl h
    _ = ∑ x ∈ U, ∑ t ∈ s, if x ∈ M t then 1 else 0 := sum_comm
    _ ≤ ∑ _ ∈ U, d := by
      refine sum_le_sum ?_
      intro x _
      rw [← sum_filter]
      simpa using r s x
    _ = _ := by simp [U]

theorem allocate [DecidableEq α] (q : ∀ t, #(M t) = 2)
    (r : ∀ s : Finset ι, ∀ x, #(s.filter (fun t => x ∈ M t)) ≤ 2*d) :
    ∃ f : ι → α × ℕ, Function.Injective f ∧ ∀ t, (f t).1 ∈ M t ∧ (f t).2 < d := by
  let W := fun t => M t ×ˢ range d
  have w : ∀ s : Finset ι, #s ≤ #(s.biUnion W) := by
    intro s
    by_cases z : 0 < d
    · apply hall_count (d := 2*d) (by omega) (fun t => by simp [W,q])
      intro S x
      refine le_trans (card_le_card ?_) (r S x.1)
      intro t m
      obtain ⟨u,v⟩ := mem_filter.mp m
      exact mem_filter.mpr ⟨u,(mem_product.mp v).1⟩
    · have e : s = ∅ := by
        by_contra i
        obtain ⟨t,m⟩ := nonempty_iff_ne_empty.mpr i
        obtain ⟨x,y⟩ := card_pos.mp (by rw [q t]; decide : 0 < #(M t))
        have u := r s x
        have v : 0 < #(s.filter (fun t => x ∈ M t)) :=
          card_pos.mpr ⟨t,mem_filter.mpr ⟨m,y⟩⟩
        omega
      simp [e]
  obtain ⟨f,u,v⟩ := (all_card_le_biUnion_card_iff_existsInjective' W).mp w
  refine ⟨f,u,fun t => ?_⟩
  have y := mem_product.mp (v t)
  exact ⟨y.1,mem_range.mp y.2⟩

#print axioms hall_count
#print axioms allocate
end Bounds1178.Trim
