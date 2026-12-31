import ErdosGraph3.RatioPascalWindow
import ErdosGraph3.RatioScaleExistence

/-!
# Checking product comparisons on a square of integer pairs

The sample space consists of every ordered pair 1 ≤ s,t ≤ n.
A pair violates the profile H at tolerance ε if some radius k with
st ≤ k² has log R(s+1,t+1) greater than H(k)+εk.
-/

noncomputable section
namespace Bounds627.Area
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ} {H : ℕ → ℝ}

def Violates (H : ℕ → ℝ) (ε : ℝ) (s t : ℕ) :=
  ∃ k : ℕ, s*t ≤ k^2 ∧ H k + ε*k < log (R (s+1) (t+1))

def errors (H : ℕ → ℝ) (ε : ℝ) (n : ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun q => Violates H ε q.1 q.2

def density (H : ℕ → ℝ) (ε : ℝ) (n : ℕ) :=
  (#(errors H ε n):ℝ) / (n:ℝ)^2

def Rare (H : ℕ → ℝ) :=
  ∀ ε > (0:ℝ), Tendsto (density H ε) atTop (𝓝 0)

def Uniform (H : ℕ → ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ k in atTop, log (P k) ≤ H k + ε*k

def Regular (H : ℕ → ℝ) :=
  ∀ n m : ℕ, 0 < n → n ≤ m → H m ≤ H n + 4*((m:ℝ)-n)

lemma mem_errors : (s,t) ∈ errors H ε n ↔
    (1 ≤ s ∧ s ≤ n) ∧ (1 ≤ t ∧ t ≤ n) ∧ Violates H ε s t := by
  simp only [errors,mem_filter,mem_product,mem_Icc,and_assoc]

lemma monotone_pair (u : s ≤ i) (v : t ≤ j) :
    R (s+1) (t+1) ≤ R (i+1) (j+1) := by
  refine (Blocks.enlarge u).trans ?_
  rw [Blocks.swap,Blocks.swap i]
  exact Blocks.enlarge v
#print axioms mem_errors
#print axioms monotone_pair
end Bounds627.Area
