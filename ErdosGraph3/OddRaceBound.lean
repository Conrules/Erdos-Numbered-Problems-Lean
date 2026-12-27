import ErdosGraph3.OddFixedParameter
import ErdosGraph3.OddRaceCut
import ErdosGraph3.OddQuadratic

/-!
# Fixed contractions and a joint moment estimate for Erdős 609

For k ≥ 1, writing f(k) for the shortest guaranteed monochromatic
odd cycle on 2^k+1 vertices with k colours, we prove

* f(k) < 22 k²,
* 5 f(k) < 58 k (k+14),
* 125 f(k) ≤ 1444 k (k+20) + 124.

A single tensor expansion over words gives a cost compatible
with 2/5 instead of 1/3. The winning events are summed together
using a finite telescoping argument. The leading coefficient in
this bound is 11.552. The growth order remains open.

https://www.erdosproblems.com/609
https://itsdavis.com/solved-conjectures/results/erdos-609-short-odd-cycles/
-/

namespace Bounds609
open SimpleGraph Race
variable {V : Type*} [Fintype V] {k : ℕ}

def wordLimit (k : ℕ) := min (2^k+1) (2*cutoff k-1)

theorem wordLimit_22 (hk : 1 ≤ k) : wordLimit k < 22*k^2 := by
  by_cases hs : k < 12
  · have h : 2^k+1 < 22*k^2 := by interval_cases k <;> decide
    exact lt_of_le_of_lt (min_le_left _ _) h
  have hu := weight_3 k
  have hv : 6282*k*(k+9) + 499 < 11000*k^2 := by
    nlinarith [Nat.mul_le_mul_right k (show 12 ≤ k by omega)]
  have hb : 0 < k^2 := by positivity
  unfold wordLimit cutoff
  omega

theorem wordLimit_long (hk : 1 ≤ k) : 5 * wordLimit k < 58*k*(k+14) := by
  by_cases hs : k < 12
  · have h : 5*(2^k+1) < 58*k*(k+14) := by interval_cases k <;> decide
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 5 (min_le_left _ _)) h
  have hu := weight_8 k
  have hv : 5792*k*(k+14) + 499 < 100*(58*k*(k+14)) := by
    nlinarith [show 12 ≤ k by omega]
  have hb : 0 < 58*k*(k+14) := by positivity
  unfold wordLimit cutoff
  omega

theorem wordLimit_leading (k : ℕ) : 125 * wordLimit k ≤ 1444*k*(k+20) + 124 := by
  have hu := weight_14 k
  rw [show 5776*k*(k+20) = 4*(1444*k*(k+20)) by ring] at hu
  unfold wordLimit cutoff
  omega

/-- Overlapping colour classes are allowed. -/
theorem cover_words (hk : 1 ≤ k) (hV : Fintype.card V = 2^k+1)
    (G : Fin k → SimpleGraph V) (cover : ∀ x y, x ≠ y → ∃ i, (G i).Adj x y) :
    ∃ i v, ∃ c : (G i).Walk v v, c.IsCycle ∧ Odd c.length ∧ c.length ≤ wordLimit k := by
  classical
  by_cases hs : k < 12
  · have hl : 2^k+1 ≤ 2*cutoff k-1 := by interval_cases k <;> decide
    rw [wordLimit,min_eq_left hl,← hV]
    exact binary_obstruction (by omega) G cover
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hV]; positivity)
  obtain ⟨a,d,hd,hc,ht⟩ := fits_cutoff k
  obtain ⟨i,v,c,hcy,ho,hb⟩ := Race.parametric (by omega) hV G cover a d hd hc ht
  have hl := hcy.support_nodup.length_le_card
  rw [List.length_tail,Walk.length_support,Nat.add_sub_cancel] at hl
  refine ⟨i,v,c,hcy,ho,?_⟩
  obtain ⟨m,hm⟩ := ho
  unfold wordLimit
  omega

theorem monochromatic_words (hk : 1 ≤ k) (hV : Fintype.card V = 2^k+1)
    (C : TopEdgeLabeling V (Fin k)) :
    ∃ i v, ∃ c : (C.labelGraph i).Walk v v,
      c.IsCycle ∧ Odd c.length ∧ c.length ≤ wordLimit k := by
  apply cover_words hk hV (fun i => C.labelGraph i)
  exact fun x y hxy => ⟨C.get x y hxy, (TopEdgeLabeling.labelGraph_adj x y).mpr ⟨hxy,rfl⟩⟩

theorem guarantees_words (hk : 1 ≤ k) : guarantees k (wordLimit k) := by
  intro c
  exact cover_words hk (Fintype.card_fin (2^k+1)) (colourPart c)
    (fun x y h => ⟨c s(x,y), h,Or.inl rfl⟩)

theorem erdos609_words (hk : 1 ≤ k) : f k ≤ wordLimit k :=
  Nat.sInf_le (s := {m | guarantees k m}) (guarantees_words hk)

theorem erdos609_22 (hk : 1 ≤ k) : f k < 22*k^2 :=
  lt_of_le_of_lt (erdos609_words hk) (wordLimit_22 hk)

theorem erdos609_58 (hk : 1 ≤ k) : 5*f k < 58*k*(k+14) :=
  lt_of_le_of_lt (Nat.mul_le_mul_left _ (erdos609_words hk)) (wordLimit_long hk)

theorem erdos609_11552 (hk : 1 ≤ k) : 125*f k ≤ 1444*k*(k+20)+124 :=
  le_trans (Nat.mul_le_mul_left _ (erdos609_words hk)) (wordLimit_leading k)

#print axioms cover_words
#print axioms monochromatic_words
#print axioms erdos609_words
#print axioms erdos609_22
#print axioms erdos609_58
#print axioms erdos609_11552
end Bounds609
