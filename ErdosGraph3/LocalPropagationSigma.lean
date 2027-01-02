import ErdosGraph3.LocalPropagationBounds

/-!
# The limiting correction at fixed local edge count

Taking the supremum over positive orders gives the limit
σ(q) of p − 1/c(p,q). This correction is nondecreasing and
tends to infinity with q.
-/

noncomputable section
namespace Bounds667.Propagation
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Flags (Dense shrink)
variable {u v z C : ℝ}

open scoped Topology

def sigma (q : ℕ) := ⨆ p : ℕ, saving q (p+1)

lemma bound (e : 1 ≤ q) :
    BddAbove (Set.range (fun p : ℕ => saving q (p+1))) := by
  refine ⟨(q:ℝ),?_⟩
  rintro _ ⟨p,rfl⟩
  exact cap (Nat.succ_pos _) e

theorem converges (e : 1 ≤ q) : Tendsto (saving q) atTop (𝓝 (sigma q)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact tendsto_atTop_ciSup (fun _ _ h => monotone e (Nat.succ_pos _) (Nat.succ_pos _)
    (Nat.add_le_add_right h 1)) (bound e)

theorem point (e : 1 ≤ q) (l : 1 ≤ p) : saving q p ≤ sigma q := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
  exact le_ciSup (bound e) n

theorem interval (h : t.choose 2 < q) : (t:ℝ) ≤ sigma q ∧ sigma q ≤ q := by
  have e : 1 ≤ q := by omega
  exact ⟨(floor h (Nat.lt_succ_self _)).trans (point e (Nat.succ_pos _)),
    ciSup_le fun n => cap (Nat.succ_pos _) e⟩

theorem increasing (e : 1 ≤ q) (h : q ≤ r) : sigma q ≤ sigma r :=
  ciSup_le fun n => (order (Nat.succ_pos n) e h).trans (point (e.trans h) (Nat.succ_pos n))

theorem diverges : Tendsto sigma atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  obtain ⟨n,h⟩ := exists_nat_gt x
  filter_upwards [eventually_gt_atTop (n.choose 2)] with q i
  exact h.le.trans (interval i).1

#print axioms converges
#print axioms point
#print axioms interval
#print axioms increasing
#print axioms diverges
end Bounds667.Propagation
