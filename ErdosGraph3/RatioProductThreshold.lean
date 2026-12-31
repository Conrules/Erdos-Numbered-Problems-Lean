import ErdosGraph3.RatioProductGraph

/-!
# The product Ramsey threshold

P(k) is one plus the largest order where a graph has product at
most k². Equivalently it is the maximum of R(s+1,t+1) over the
finite relevant pairs of clique and independence bounds.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

def pairs (k : ℕ) := ((range (k^2+1)) ×ˢ (range (k^2+1))).filter
  fun u => u.1 * u.2 ≤ k^2

def P (k : ℕ) := (pairs k).sup fun u => R (u.1+1) (u.2+1)

lemma mem_pairs : (s,t) ∈ pairs k ↔ s ≤ k^2 ∧ t ≤ k^2 ∧ s*t ≤ k^2 := by
  simp [pairs,and_assoc]

lemma pair_le (h : (s,t) ∈ pairs k) : R (s+1) (t+1) ≤ P k :=
  Finset.le_sup (f := fun u => R (u.1+1) (u.2+1)) h

lemma diag_le (k : ℕ) : RamseyGaps.diag (k+1) ≤ P k := by
  have w : k ≤ k^2 := Nat.le_self_pow (by decide) _
  exact pair_le (mem_pairs.mpr ⟨w,w,by rw [pow_two]⟩)

lemma P_pos (k : ℕ) : 0 < P k := (positive k k).trans_le (diag_le k)

theorem product_threshold (n k : ℕ) : p n ≤ k^2 ↔ n < P k := by
  constructor
  · intro h
    by_cases i : n = 0
    · exact i ▸ P_pos k
    obtain ⟨s,t,g,e⟩ := realize n
    obtain ⟨a,b⟩ := factors (Nat.pos_of_ne_zero i) g
    have q := e.trans_le h
    exact g.trans_le (pair_le (mem_pairs.mpr ⟨(Nat.le_mul_of_pos_right s b).trans q,
      (Nat.le_mul_of_pos_left t a).trans q,q⟩))
  intro h
  obtain ⟨⟨s,t⟩,i,u⟩ := Finset.lt_sup_iff.mp h
  exact (raw u).trans (mem_pairs.mp i).2.2
#print axioms diag_le
#print axioms product_threshold
end Bounds627
