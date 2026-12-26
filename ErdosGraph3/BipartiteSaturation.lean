import ErdosGraph3.BipartiteShortfall

/-!
# No full-degree row can have a shortfall

All deficient columns seen from full-degree rows must be the
same column. Indeed the full-degree neighbours of any such
column lie in one small set. Charging each low vertex for
the missing hits in that set, two different columns would
have more than t common neighbours.

A full-degree row with no shortfall exists, so dt is even.
Counting the edges inside a neighbourhood now prohibits a
shortfall on any edge from a full-degree vertex. This also
rules out the single remaining column.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}
variable {H : Finset V} {b : ℕ}

theorem loss_le (G : SimpleGraph V) [DecidableRel G.Adj] (m t : ℕ) (x : V) (S : Finset V) :
    ∑ y ∈ S, lack G m t x y ≤ loss G m t x :=
  sum_le_sum_of_subset (subset_univ S)

theorem Frame.even (h : Frame G m t b H) : ∃ a : ℕ, top m t * t = 2*a := by
  have sub : ¬ H ⊆ trouble G m t H := fun i =>
    (not_le.mpr (h.small_trouble.trans_lt h.plenty)) (card_le_card i)
  obtain ⟨x,hx,n⟩ := Finset.not_subset.mp sub
  have u : loss G m t x = 0 := by
    by_contra e
    exact n (mem_filter.mpr ⟨hx,e⟩)
  have w := h.walk x x
  rw [h.high hx,if_neg (G.loopless.irrefl _)] at w
  obtain ⟨a,e⟩ := local_even G x
  have z := loss_le G m t x (G.neighborFinset x)
  exact ⟨a,by omega⟩

theorem Frame.on_edge (h : Frame G m t b H) (hx : x ∈ H) (a : G.Adj x y) :
    lack G m t x y = 0 := by
  have w := h.walk x x
  rw [h.high hx,if_neg (G.loopless.irrefl _)] at w
  obtain ⟨j,e⟩ := local_even G x
  obtain ⟨i,b⟩ := h.even
  have z := (loss_le G m t x (G.neighborFinset x)).trans (h.unit hx)
  have c := single_le_sum (f := lack G m t x) (fun _ _ => Nat.zero_le _)
    ((G.mem_neighborFinset _ _).mpr a)
  omega

theorem Frame.cover (h : Frame G m t b H) (hx : x ∈ H) (u : lack G m t x y ≠ 0) :
    G.neighborFinset y ∩ H ⊆ trouble G m t H := by
  intro i hi
  obtain ⟨a,ih⟩ := mem_inter.mp hi
  have p := single_le_sum (f := lack G m t x) (fun _ _ => Nat.zero_le _)
    ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp a).symm)
  rw [h.exchange ih hx] at p
  exact mem_filter.mpr ⟨ih,fun e => u (Nat.eq_zero_of_le_zero
    ((p.trans (loss_le _ _ _ _ _)).trans e.le))⟩

theorem Frame.column_low (h : Frame G m t b H) (hx : x ∈ H) (v : lack G m t x y ≠ 0) :
    y ∉ H := by
  intro hy
  apply v
  by_cases ne : x = y
  · subst y; simp [lack,drop,h.high hx]
  simp [lack,ne,h.full hx hy ne]

theorem Frame.column (h : Frame G m t b H) (hx : x ∈ H) (u : lack G m t x y ≠ 0)
    {i : V} (hi : i ∈ H) (v : lack G m t i z ≠ 0) : y = z := by
  by_contra ne
  let B := G.neighborFinset y ∩ H
  let C := G.neighborFinset z ∩ H
  have l : #(B ∪ C) ≤ #(trouble G m t H) :=
    card_le_card (union_subset (h.cover hx u) (h.cover hi v))
  have r : #(B ∩ C) ≤ t :=
    (card_le_card (inter_subset_inter (inter_subset_left : B ⊆ G.neighborFinset y)
      (inter_subset_left : C ⊆ G.neighborFinset z))).trans (h.cap ne)
  have c : #(trouble G m t H) + 2*(t*m+1) ≤ top m t + #B + #C :=
    h.two_columns (h.column_low hx u) (h.column_low hi v) ne
  have : 2*t ≤ t*m := by nlinarith [h.large]
  have := card_inter_add_card_union B C
  unfold top at c
  omega

theorem Frame.saturated (h : Frame G m t b H) (hx : x ∈ H) (y : V) :
    lack G m t x y = 0 := by
  by_contra u
  have p : 0 < #(G.neighborFinset y ∩ H) :=
    lt_of_lt_of_le (by have := h.spread; omega) (h.lower y)
  obtain ⟨i,hi⟩ := card_pos.mp p
  have a := (G.mem_neighborFinset _ _).mp (mem_inter.mp hi).1
  have ih := (mem_inter.mp hi).2
  have n := (mem_filter.mp (h.cover hx u hi)).2
  apply n
  apply sum_eq_zero
  intro z _
  by_contra v
  have e := h.column hx u ih v
  subst z
  exact v (h.on_edge ih a.symm)

#print axioms Frame.saturated
end Bounds558.Extremal
