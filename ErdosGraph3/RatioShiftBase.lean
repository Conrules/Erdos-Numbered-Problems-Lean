import ErdosGraph3.RatioAreaLink

/-!
# Using the product of the target clique sizes

The pairs tested here are the actual clique targets s+1,t+1 from
2 through N+1, as in the product comparison in arXiv:2512.16062.
The condition allows an exponential tolerance with arbitrarily small
exponent and exceptional sets of natural density zero.
-/

noncomputable section
namespace Bounds627.Shift
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal Bounds627.Area
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ}

def fails (ε : ℝ) (s t : ℕ) :=
  ∃ k : ℕ, (s+1)*(t+1) ≤ k^2 ∧ diagonal k + ε*k < log (R (s+1) (t+1))

def exceptional (ε : ℝ) (n : ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun q => fails ε q.1 q.2

def rate (ε : ℝ) (n : ℕ) := (#(exceptional ε n):ℝ) / (n:ℝ)^2

def Sparse : Prop := ∀ ε > (0:ℝ), Tendsto (rate ε) atTop (𝓝 0)

lemma included (ε : ℝ) (n : ℕ) : exceptional ε n ⊆ errors diagonal ε n := by
  rintro ⟨s,t⟩ l
  obtain ⟨j,k,h,g⟩ := mem_filter.mp l
  exact mem_filter.mpr ⟨j,k,(Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)).trans h,g⟩

lemma sparse_of_rare (h : Rare diagonal) : Sparse := by
  intro ε p
  refine tendsto_const_nhds.squeeze (h ε p) (fun n => ?_) (fun n => ?_)
  · unfold rate
    positivity
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (included ε n))) (sq_nonneg _)

lemma radius (h : s*t ≤ k^2) (a : s ≤ 21*k) (b : t ≤ 21*k) :
    (s+1)*(t+1) ≤ (k+21)^2 := by
  nlinarith only [h,a,b]
#print axioms included
#print axioms sparse_of_rare
#print axioms radius
end Bounds627.Shift
