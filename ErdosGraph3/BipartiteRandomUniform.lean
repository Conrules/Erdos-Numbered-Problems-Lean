import ErdosGraph3.BipartiteRandomParameter

/-!
# Simultaneous growth of the three parameters in Erdős 558

For arbitrary positive integer parameters satisfying
s²(1+log k) = o(t) the asymptotic answer is t k^s.
Fixed part sizes with a growing number of colours are a
different regime.
-/

noncomputable section
namespace Bounds558.Sample
open Finset SimpleGraph Real
open scoped Classical

variable {V I E : Type} {A B : Finset V} {n m k s t j : ℕ} {z x y a b c : ℝ}

open Moment (R forced ceiling)

open Filter
open scoped Topology

/-- All three inputs can vary. Their only size condition is
s²(1 + log k) = o(t), expressed through a ratio. -/
theorem uniform {ι : Type} {l : Filter ι} (K S T : ι → ℕ)
    (e : ∀ᶠ i in l, 1 ≤ K i ∧ 1 ≤ S i ∧ 1 ≤ T i)
    (h : Tendsto (fun i => parameter (K i) (S i) (T i)) l (𝓝 0)) :
    Tendsto (fun i => (R (K i) (S i) (T i):ℝ)/((T i:ℝ)*(K i:ℝ)^(S i))) l (𝓝 1) := by
  let d := fun i => parameter (K i) (S i) (T i)
  have b : Tendsto (fun i => 1-√(4*d i+4*√(d i))) l (𝓝 1) := by
    simpa [d] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=l)).sub
      (((h.const_mul 4).add (h.sqrt.const_mul 4)).sqrt)
  have c : Tendsto (fun i => 1+d i) l (𝓝 1) := by simpa [d] using h.const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b c ?_ ?_
  · filter_upwards [e] with i a
    exact (sub_le_sub_left (sqrt_le_sqrt (bound_cost a.1 a.2.1 a.2.2)) 1).trans
      (left a.1 a.2.1 a.2.2)
  filter_upwards [e] with i a
  exact (right a.1 a.2.1 a.2.2).trans (add_le_add_right (term_le a.1 _ _) 1)

theorem fixed (a : 1 ≤ k) (b : 1 ≤ s) :
    Tendsto (fun t : ℕ => (R k s t:ℝ)/((t:ℝ)*(k:ℝ)^s)) atTop (𝓝 1) := by
  apply uniform (fun _ => k) (fun _ => s) id
  · filter_upwards [eventually_ge_atTop 1] with i p
    exact ⟨a,b,p⟩
  exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

#print axioms uniform
#print axioms fixed
end Bounds558.Sample
