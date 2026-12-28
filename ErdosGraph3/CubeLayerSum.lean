import ErdosGraph3.CubeLayerRate

/-!
# Finite bound from the two parallel-pair scores of every layer

The total allowance is unrestricted across layers, directions,
and partners. An allowance of zero suffices when every layer of
every two directions has at least one orientation in which holes
are at least as numerous as doubles. The resulting bound then
has order square root of the number of directions.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Layer

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V} {f : Rules V}
  {e : ℕ → V → V → ℝ}

def total (I : Finset V) (e : ℕ → V → V → ℝ) :=
  ∑ k ∈ range (Fintype.card V+1), ∑ i ∈ I, ∑ j ∈ I, e k i j

def Covered (I : Finset V) (f : Rules V) (e : ℕ → V → V → ℝ) :=
  ∀ k, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → entry f k i j ≤ e k i j ∨ entry f k j i ≤ e k j i

theorem Covered.sum (b : Blind I f) (a : Covered I f e)
    (nn : ∀ k, ∀ i ∈ I, ∀ j ∈ I, 0 ≤ e k i j) (D : ℕ) :
    (∑ i ∈ I, bias f i) ≤ 2 * Real.sqrt (2*I.card-1) + 2*D +
      total I e / (max 1 D : ℕ) := by
  rcases I.eq_empty_or_nonempty with y|⟨p,_⟩
  · rw [y]
    simp only [sum_empty,total,sum_const_zero,zero_div,add_zero]
    positivity
  obtain ⟨A,u,h⟩ := menu p D
  let L := range (Fintype.card V+1)
  have t := sum_le_sum (s := L) (fun k _ => cover (nn k) (a k) u h)
  rw [sum_comm,sum_comm (s := L) (t := range I.card)] at t
  have v := t.trans (sum_le_sum (s := range I.card) fun r hr =>
    cost_sum (u r) (h r ((mem_range.mp hr).trans_le (card_le_univ _))))
  have z := v.trans (budget_sum I.card D)
  have q (i : V) (hi : i ∈ I) :
      (∑ k ∈ L, (piece f k i - bill I (e k) D i)) =
        bias f i - ∑ k ∈ L, bill I (e k) D i := by
    rw [sum_sub_distrib,piece_sum b hi]
  rw [sum_congr rfl q,sum_sub_distrib,sum_comm (s := I) (t := L)] at z
  simp only [bill,div_eq_mul_inv,← sum_mul] at z
  rw [← div_eq_mul_inv] at z
  exact sub_le_iff_le_add.mp z

def OneSided (I : Finset V) (f : Rules V) :=
  ∀ k, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → entry f k i j ≤ 0 ∨ entry f k j i ≤ 0

theorem OneSided.sum (b : Blind I f) (a : OneSided I f) :
    (∑ i ∈ I, bias f i) ≤ 2 * Real.sqrt (2*I.card-1) := by
  have w : Covered I f (fun _ _ _ => 0) := a
  simpa [total] using w.sum b (fun _ _ _ _ _ => le_rfl) 0

theorem OneSided.positive (b : Blind I f) (a : OneSided I f) :
    (∑ i ∈ I, max (bias f i) 0) ≤ 2 * Real.sqrt (2*I.card-1) := by
  let J := I.filter (fun i => 0 < bias f i)
  have s : J ⊆ I := filter_subset _ _
  have g : OneSided J f := fun k i hi j hj => a k i (s hi) j (s hj)
  have t := g.sum (fun i hi => b i (s hi))
  have u (i : V) : max (bias f i) 0 = if 0 < bias f i then bias f i else 0 := by
    split
    · exact max_eq_left (by order)
    · exact max_eq_right (by order)
  simp only [u,← sum_filter]
  exact t.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (by linarith [show (J.card : ℝ) ≤ I.card from by exact_mod_cast card_le_card s]))
    (by norm_num))

def Directed (I : Finset V) (f : Rules V) :=
  ∀ k, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Blocked f k i j ∨ Blocked f k j i

theorem Directed.oneSided (a : Directed I f) : OneSided I f :=
  fun k i hi j hj ne => (a k i hi j hj ne).imp
    (fun h => h.entry_nonpos ne) (fun h => h.entry_nonpos ne.symm)

omit [Fintype V] in
theorem Directed.free (a : Directed I f) : SquareFree I f := by
  intro i hi j hj lt x ni nj d r s t
  exact (a x.card i hi j hj lt.ne).elim (fun h => h x ni nj rfl d r) (fun h => h x nj ni rfl s t)

end Layer

#print axioms Layer.Covered.sum
#print axioms Layer.OneSided.positive
#print axioms Layer.Directed.free
end Bounds86
