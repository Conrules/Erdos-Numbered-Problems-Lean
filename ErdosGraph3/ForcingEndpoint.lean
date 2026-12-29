import ErdosGraph3.ForcingCheap
import ErdosGraph3.ForcingSwap

/-!
# Erdős 766. Strictness at the upper endpoint for fixed patterns

For every k ≥ 2, once n is at least k and sufficientOrder k,
the last value at ⌊k²/4⌋ strictly exceeds every earlier value
with a positive number of edges. The smaller threshold Cheap
often suffices. These are statements about the minimum over
fixed forbidden graphs, the version on erdosproblems.com.
Strictness at all interior steps is a separate problem.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

variable {s t d : ℕ} {A : Finset (Fin k)} {B : Finset (Fin n)}

open scoped ENat
open Filter

theorem terminal_by_cut (kn : k ≤ n) (h : 0 < l) (v : l < (across A).edgeSet.ncard)
    (p : (extremalNumber n (across A) : ℕ∞) ≤ minExtremalNumber n k (across A).edgeSet.ncard) :
    minExtremalNumber n k l < minExtremalNumber n k (across A).edgeSet.ncard := by
  obtain ⟨K,r,e⟩ := choose_edges v.le
  have t : K < across A := lt_of_le_of_ne r (by rintro rfl; omega)
  rw [← e]
  exact (across_survives t).strict kn (by omega) Nat.one_pos p

theorem terminal_test (hk : 2 ≤ k) (kn : k ≤ n) (h : 0 < l) (v : l < k^2/4)
    (test : Cheap n (k/2-1) (k-k/2-1)) :
    minExtremalNumber n k l < minExtremalNumber n k (k^2/4) := by
  obtain ⟨H,e,p⟩ := minimum n (quarter k)
  obtain ⟨size,u⟩ := balanced_parameters hk
  have r := (minimizer_shape size u.le test p.le).1
  obtain ⟨A,rfl⟩ := full_pattern e r
  rw [← e] at p ⊢
  exact terminal_by_cut kn h (v.trans_eq e.symm) p.le

theorem erdos_766_fixed_last (hk : 2 ≤ k) (kn : k ≤ n)
    (large : sufficientOrder k ≤ n) (h : 0 < l) (v : l < k^2/4) :
    minExtremalNumber n k l < minExtremalNumber n k (k^2/4) :=
  terminal_test hk kn h v (cheap_balanced hk large)

theorem erdos_766_fixed_terminal (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, k < l → l < k^2/4 →
      minExtremalNumber n k l < minExtremalNumber n k (k^2/4) := by
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop (sufficientOrder k)] with n kn large
  intro l kl lq
  have hk : 2 ≤ k := by
    by_contra! bad
    have v : k^2 ≤ 1 := by nlinarith
    omega
  exact erdos_766_fixed_last hk kn large (by omega) lq

/-- When consecutive fixed thresholds coincide in the range
of the star test, a minimizing bipartite pattern must omit
an edge from every complete cut containing it. -/
theorem interior_obstruction (kn : k ≤ n) (h : 0 < l) (u : l < m)
    (size : (s+1)+(t+1)=k) (v : m ≤ (s+1)*(t+1)) (test : Cheap n s t)
    (eq : minExtremalNumber n k l = minExtremalNumber n k m)
    (e : H.edgeSet.ncard = m)
    (opt : (extremalNumber n H : ℕ∞) = minExtremalNumber n k m) :
    (∃ A, H ≤ across A) ∧ ∀ A, H ≤ across A → H < across A := by
  refine ⟨(minimizer_shape size v test opt.le).2,fun A z => z.lt_of_ne ?_⟩
  rintro rfl
  subst m
  exact (terminal_by_cut kn h u opt.le).ne eq

#print axioms terminal_test
#print axioms erdos_766_fixed_last
#print axioms erdos_766_fixed_terminal
#print axioms interior_obstruction
end Bounds766
