import ErdosGraph3.DegenerateReach
import ErdosGraph3.DegenerateLocal

/-!
# A rooted component needs at least one edge per extra vertex

When this lower bound is tight, every added vertex has
exactly one earlier neighbour in an order growing the core.
It suffices to verify the edge count, with no ordering data.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}


lemma first (b : deg G A x ≤ 1) (h : Grows G (insert x A) (B.erase x)) :
    Grows G A B := by
  intro T i v
  rcases (T.erase x).eq_empty_or_nonempty with t|t
  · have f : ∀ y ∈ T, y = x := by
      intro y j
      by_contra w
      have a := mem_erase.mpr ⟨w,j⟩
      rw [t] at a
      exact notMem_empty _ a
    obtain ⟨y,j⟩ := v
    have a : ∀ z ∈ A ∪ T, G.Adj x z → z ∈ Bounds567.near G A x :=
      fun _ k e => mem_near.mpr ⟨(mem_union.mp k).resolve_right
        (fun r => e.ne (f _ r).symm),e⟩
    exact ⟨x,f y j ▸ j,fun _ k _ l e g => card_le_one_iff.mp b (a _ k e) (a _ l g)⟩
  obtain ⟨y,j,a⟩ := h (T.erase x) (erase_subset_erase x i) t
  refine ⟨y,(mem_erase.mp j).2,a.mono ?_⟩
  intro z k
  rcases mem_union.mp k with r|r
  · exact mem_union_left _ (mem_insert_of_mem r)
  by_cases e : z = x
  · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
  exact mem_union_right _ (mem_erase.mpr ⟨e,r⟩)

theorem count (p : Separate G P) (h : Rooted G A P) (i : A ⊆ P) :
    edges G A + #(P \ A) ≤ edges G P ∧
    (edges G P ≤ edges G A + #(P \ A) → Grows G A (P \ A)) := by
  generalize eq : P \ A = B
  induction B using Finset.strongInductionOn generalizing A with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with l|l
    · rw [l] at eq ⊢
      exact ⟨by simpa using edges_mono G i,fun _ T j v => by
        obtain ⟨x,r⟩ := v
        exact (notMem_empty x (j r)).elim⟩
    obtain ⟨x,u,b⟩ := front p h i (eq.symm ▸ l)
    have j : x ∈ B := eq ▸ u
    have a : insert x A ⊆ P := insert_subset (mem_sdiff.mp u).1 i
    have z : Rooted G (insert x A) P := by
      intro y m
      obtain ⟨r,s,w⟩ := h y m
      exact ⟨r,mem_insert_of_mem s,w⟩
    have e : P \ insert x A = B.erase x := by
      rw [←eq]; ext; simp; tauto
    obtain ⟨c,v⟩ := ih _ (erase_ssubset j) z a e
    rw [add_edges G (mem_sdiff.mp u).2] at c v
    have := card_erase_add_one j
    exact ⟨by omega,fun f => first (by omega) (v (by omega))⟩

#print axioms first
#print axioms count
end Bounds545.Sparse
