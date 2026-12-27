import ErdosGraph3.OddQuadratic
import ErdosGraph3.OddCut
import ErdosGraph3.OddParameter

/-!
# Short monochromatic odd cycles, Erdős problem 609

On 2^k+1 vertices the guaranteed length satisfies both
  2 f(k) < 55 k²  and  2 f(k) < 29 k(k+15)  for all positive k.
The more precise finite bound is the minimum of the order and
the odd integer just below twice Sharp.cutoff k. Its leading
coefficient is at most 7234/500.

The range of the tensor-frame argument is extended by estimating
the cross terms after removal of the diagonal, and by controlling
the mixed norm using both parities at a single vertex. A cubic
bound for the discounted exponential and the exact geometric tail
give the other improvement. The growth order remains open.

https://www.erdosproblems.com/609
https://itsdavis.com/solved-conjectures/results/erdos-609-short-odd-cycles/
-/

namespace Bounds609
open SimpleGraph Sharp
variable {V : Type*} [Fintype V] {k : ℕ}

def cycleLimit (k : ℕ) := min (2^k+1) (2*cutoff k-1)

theorem cycleLimit_twice (hk : 1 ≤ k) : 2 * cycleLimit k < 55*k^2 := by
  by_cases hs : k < 12
  · have h : 2*(2^k+1) < 55*k^2 := by interval_cases k <;> decide
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (min_le_left _ _)) h
  have hu := weight_3 k
  have hv : 7842*k*(k+9) + 499 < 13750*k^2 := by
    nlinarith [Nat.mul_le_mul_right k (show 12 ≤ k by omega)]
  have hb : 0 < k^2 := by positivity
  unfold cycleLimit cutoff
  omega

theorem cycleLimit_long (hk : 1 ≤ k) : 2 * cycleLimit k < 29*k*(k+15) := by
  by_cases hs : k < 12
  · have h : 2*(2^k+1) < 29*k*(k+15) := by interval_cases k <;> decide
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (min_le_left _ _)) h
  have hu := weight_9 k
  have hv : 7244*k*(k+15) + 499 < 250 * (29*k*(k+15)) := by
    nlinarith [show 12 ≤ k by omega]
  have hb : 0 < 29*k*(k+15) := by positivity
  unfold cycleLimit cutoff
  omega

theorem cycleLimit_leading (k : ℕ) : 500 * cycleLimit k ≤ 7234*k*(k+20) + 499 := by
  have hu := weight_14 k
  unfold cycleLimit cutoff
  omega

/-- Overlapping colour classes are allowed. -/
theorem cover_sharp (hk : 1 ≤ k) (hV : Fintype.card V = 2^k+1)
    (G : Fin k → SimpleGraph V) (cover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i v, ∃ c : (G i).Walk v v, c.IsCycle ∧ Odd c.length ∧ c.length ≤ cycleLimit k := by
  classical
  by_cases hs : k < 12
  · have hl : 2^k+1 ≤ 2*cutoff k-1 := by interval_cases k <;> decide
    rw [cycleLimit,min_eq_left hl,← hV]
    exact binary_obstruction (by omega) G cover
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  obtain ⟨a,d,hd,hc,ht⟩ := fits_cutoff k
  obtain ⟨i,v,c,hcy,ho,hb⟩ := Sharp.parametric (by omega) hV G cover a d hd hc ht
  have hl := hcy.support_nodup.length_le_card
  rw [List.length_tail,Walk.length_support,Nat.add_sub_cancel] at hl
  refine ⟨i,v,c,hcy,ho,?_⟩
  obtain ⟨m,hm⟩ := ho
  unfold cycleLimit
  omega

theorem monochromatic_sharp (hk : 1 ≤ k) (hV : Fintype.card V = 2^k+1)
    (C : TopEdgeLabeling V (Fin k)) :
    ∃ i v, ∃ c : (C.labelGraph i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ cycleLimit k := by
  apply cover_sharp hk hV (fun i => C.labelGraph i)
  exact fun x y hxy => ⟨C.get x y hxy, (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy,rfl⟩⟩

theorem guarantees_sharp (hk : 1 ≤ k) : guarantees k (cycleLimit k) := by
  intro c
  exact cover_sharp hk (Fintype.card_fin (2^k+1)) (colourPart c)
    (fun x y h => ⟨c s(x,y), h,Or.inl rfl⟩)

theorem erdos609_sharp (hk : 1 ≤ k) : f k ≤ cycleLimit k :=
  Nat.sInf_le (s := {m | guarantees k m}) (guarantees_sharp hk)

theorem erdos609_uniform (hk : 1 ≤ k) : 2*f k < 55*k^2 :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (erdos609_sharp hk)) (cycleLimit_twice hk)

theorem erdos609_long (hk : 1 ≤ k) : 2*f k < 29*k*(k+15) :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (erdos609_sharp hk)) (cycleLimit_long hk)

theorem erdos609_leading (hk : 1 ≤ k) : 500*f k ≤ 7234*k*(k+20)+499 :=
  le_trans (Nat.mul_le_mul_left _ (erdos609_sharp hk)) (cycleLimit_leading k)

#print axioms cover_sharp
#print axioms monochromatic_sharp
#print axioms erdos609_sharp
#print axioms erdos609_uniform
#print axioms erdos609_long
#print axioms erdos609_leading
end Bounds609
