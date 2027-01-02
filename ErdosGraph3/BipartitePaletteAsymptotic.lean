import ErdosGraph3.BipartitePaletteError

/-!
# The two-vertex side of Erdős 558, asymptotically

For each fixed t ≥ 2 the quotient R_k(K_{2,t})/k² tends
to t−1 over all k. The explicit error with coefficient
arbitrarily close to 2√(t−1) is on an infinite subsequence.
This does not give exact Ramsey numbers in general.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

open Bounds766.PrimeWindow Filter
open scoped Topology
variable {k n s q r p t : ℕ} {a b c d u v : ℝ}

open Moment (R forced ceiling)

theorem frequent (h : 1 ≤ t) (w : 2*√(t:ℝ) < c) :
    ∃ᶠ k : ℕ in atTop, (t:ℝ)*k^2 < R k 2 (t+1) + c*k*√(k:ℝ) := by
  obtain ⟨N,b⟩ := eventually_atTop.1 (recursive h (constant h w))
  refine frequently_atTop.2 fun n => ?_
  obtain ⟨r,l,p⟩ := unbounded h (max N n)
  obtain ⟨s,y,v⟩ := b r (by omega) p
  refine ⟨r+s,by omega,?_⟩
  rw [Nat.cast_add]
  exact difference h w y v

theorem error_interval (h : 1 ≤ t) (w : 2*√(t:ℝ) < c) :
    Set.Infinite {k : ℕ |
      (t:ℝ)*k^2 - c*k*√(k:ℝ) < R k 2 (t+1) ∧ R k 2 (t+1) ≤ t*k^2+k} := by
  intro f
  obtain ⟨N,b⟩ := f.bddAbove
  obtain ⟨k,i,j⟩ := frequently_atTop.1 (frequent h w) (N+t+3)
  have v := ceiling (upper_all (by omega : 3 ≤ k) h (by omega))
  have z : k ≤ N := b (show k ∈ _ from ⟨by linarith only [j],v⟩)
  omega

theorem erdos558_two (p : 2 ≤ t) :
    Tendsto (fun k : ℕ => (R k 2 t:ℝ)/(k:ℝ)^2) atTop (𝓝 ((t:ℝ)-1)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  rw [Nat.cast_succ,add_sub_cancel_right]
  exact limit (by omega)

#print axioms frequent
#print axioms error_interval
#print axioms erdos558_two
end Bounds558.Palette
