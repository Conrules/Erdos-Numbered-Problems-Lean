import ErdosGraph3.RamseyInverseEndpoint
import Mathlib.Topology.Sequences

/-!
# Dyadic mantissas of powers of three

The mantissas stay in a compact interval. Ratios of two terms
correspond to positive powers of three divided by powers of two.
-/

noncomputable section
namespace RamseyGaps.Mesh
open Filter Real
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

def index (j : ℕ) := Nat.log 2 (3^j)

def mantissa (j : ℕ) : ℝ := 3^j / 2^(index j)

lemma bounded (j : ℕ) : mantissa j ∈ Set.Icc (1:ℝ) 2 := by
  have g : (2:ℝ)^(index j) ≤ 3^j := by
    exact_mod_cast Nat.pow_log_le_self 2 (show (3:ℕ)^j ≠ 0 by positivity)
  have h : (3:ℝ)^j < 2^(index j+1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) (3^j)
  rw [pow_succ'] at h
  exact ⟨(one_le_div (by positivity)).mpr g,(div_le_iff₀ (by positivity)).mpr h.le⟩

lemma distinct (p : 0 < a) (b : ℕ) : (3:ℝ)^a ≠ 2^b := by
  intro e
  have h : (3:ℕ)^a = 2^b := by exact_mod_cast e
  have g : 3 ∣ (2:ℕ)^b := h ▸ dvd_pow_self _ p.ne'
  exact (by decide : ¬(3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow g)

lemma ratio (l : i < j) :
    mantissa j / mantissa i = (3:ℝ)^(j-i) / 2^(index j-index i) := by
  have h : index i ≤ index j := Nat.log_mono_right (Nat.pow_le_pow_right (by decide) l.le)
  rw [mantissa,mantissa,pow_sub₀ _ (by norm_num : (3:ℝ) ≠ 0) l.le,
    pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) h]
  field_simp
#print axioms bounded
#print axioms distinct
#print axioms ratio
end RamseyGaps.Mesh
