import ErdosGraph3.CubeClassify
import Mathlib.Data.Nat.Log

/-!
# Erdős 86 with logarithmically many parity queries per pair

For every excess ε there are constants N and B. At dimension n
one may use ⌊log_B n⌋ arbitrary parity queries and an arbitrary
readout for each pair of directions. Errors are allowed on a
1/(2N³) fraction of all squares for that pair, independently of n.
For a fixed query budget the conclusion is supersaturation.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter
variable {N r n : ℕ}

def queryBase (N : ℕ) := 2*N*(2*(N^4+1))^((N+1)/2)

theorem queryBase_gt (h : 0 < N) : 1 < queryBase N := by
  have e : 1 ≤ (2*(N^4+1))^((N+1)/2) := one_le_pow₀ (by omega)
  exact lt_of_lt_of_le (show 1 < 2*N by omega) (Nat.le_mul_of_pos_right _ e)

theorem querySize_le (h : 0 < N) (v : 0 < r) : querySize N r ≤ queryBase N ^ r := by
  let m := (N+1)/2
  let b := N^4+1
  have y : 2 ≤ 2^r := Nat.le_self_pow (by omega) _
  have e : b^r+1 ≤ (2*b)^r := by
    rw [mul_pow]
    have p : 0 < b^r := by unfold b; positivity
    exact (show b^r+1 ≤ 2*b^r by omega).trans (Nat.mul_le_mul_right _ y)
  have a : 0 < (b^r+1)^m := by positivity
  have w : 2*N ≤ (2*N)^r := Nat.le_self_pow (by omega) _
  change N*((b^r+1)^m+1) ≤ (2*N*(2*b)^m)^r
  rw [mul_pow,← pow_mul,mul_comm m r,pow_mul]
  refine le_trans (Nat.mul_le_mul_left N (show (b^r+1)^m+1 ≤ 2*(b^r+1)^m by omega)) ?_
  rw [← mul_assoc,mul_comm N 2]
  exact Nat.mul_le_mul w (Nat.pow_le_pow_left e m)

theorem query_log (h : 0 < N) (s : queryBase N ≤ n) :
    querySize N (Nat.log (queryBase N) n) ≤ n :=
  (querySize_le h (Nat.log_pos (queryBase_gt h) s)).trans
    (Nat.pow_log_le_self _ (by have := queryBase_gt h; omega))

theorem query_scale (ε : ℝ) (he : 0 < ε) : ∃ N : ℕ, 0 < N ∧ 7 ≤ (N : ℝ)*(2*ε) := by
  obtain ⟨N,v⟩ := exists_nat_gt (7 / (2*ε))
  have t : 0 < (N : ℝ) := lt_trans (by positivity) v
  exact ⟨N,by exact_mod_cast t,((div_lt_iff₀ (by positivity)).mp v).le⟩

theorem erdos_86_log_queries (ε : ℝ) (he : 0 < ε) :
    ∃ N B : ℕ, 0 < N ∧ 1 < B ∧ ∀ n ≥ B, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ cube n → PairQueries N (Nat.log B n) (edgeRule H) →
      (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) → cycleGraph 4 ⊑ H := by
  obtain ⟨N,p,u⟩ := query_scale ε he
  exact ⟨N,queryBase N,p,queryBase_gt p,fun _ hn _ h c =>
    erdos_86_queries p (query_log p hn) h c u⟩

theorem erdos_86_fixed_queries (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ r : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ cube n → PairQueries N r (edgeRule H) →
      (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
      η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨N,p,u⟩ := query_scale ε he
  refine ⟨N,p,fun r => ?_⟩
  let m := querySize N r
  have z : (1 : ℝ) < m := by
    have a : 2 ≤ m := querySize_ge p r
    exact_mod_cast (show 1 < m by omega)
  have w : 0 < ((m : ℝ)-1)*m*(N : ℝ)^4 := by
    have a := sub_pos.mpr z
    have b : 0 < (m : ℝ) := by linarith
    positivity
  refine ⟨_,inv_pos.mpr w,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn H h c b
  exact ⟨(inv_mul_le_iff₀ w).mpr (query_squares p le_rfl hn h c u b),
    erdos_86_queries p hn h c u b⟩

#print axioms query_log
#print axioms erdos_86_log_queries
#print axioms erdos_86_fixed_queries
end Bounds86
