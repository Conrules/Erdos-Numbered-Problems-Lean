import ErdosGraph3.LocalIncrementsRegions

/-!
# Fixed comparison indices that work for all large orders

For at least t−1 distinct fixed edge counts q up to choose(t,2),
the strict comparison at q holds at every sufficiently large
order. Whenever σ increases, its difference determines the
leading coefficient of the gap.
-/

noncomputable section
namespace Bounds667.Increments
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Propagation (saving sigma positive converges)
open Sphere (steps)
open scoped Topology

def Persistent (q : ℕ) := 1 ≤ q ∧ ∀ᶠ p in atTop, q ∈ steps p

theorem gap_limit (e : 1 ≤ q) :
    Tendsto (fun p : ℕ => (p:ℝ)^2*(c p (q+1) - c p q)) atTop
      (𝓝 (sigma (q+1)-sigma q)) := by
  have w := (Propagation.second_order (Nat.succ_pos q)).sub (Propagation.second_order e)
  refine w.congr' ?_
  filter_upwards with n
  ring

theorem persists (e : 1 ≤ q) (h : sigma q < sigma (q+1)) : Persistent q := by
  refine ⟨e,?_⟩
  have t := (converges (Nat.succ_pos q)).eventually (lt_mem_nhds h)
  filter_upwards [t,eventually_ge_atTop 4,eventually_gt_atTop q] with p j l a
  have b := Sphere.enough l
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨e,a.trans_le b⟩,?_⟩
  exact (strict_iff (by omega) e (by omega)).mp
    ((Propagation.point e (by omega : 1 ≤ p)).trans_lt j)

theorem permanent (t : ℕ) :
    t-1 ≤ #((Icc 1 (t.choose 2)).filter Persistent) := by
  apply (triangular t).trans
  refine card_le_card ?_
  intro q i
  obtain ⟨u,v⟩ := mem_filter.mp i
  obtain ⟨g,l⟩ := mem_Ico.mp u
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨g,Nat.le_of_lt_succ l⟩,persists g v⟩

#print axioms gap_limit
#print axioms persists
#print axioms permanent
end Bounds667.Increments
