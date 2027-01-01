import ErdosGraph3.LocalGirthConvex

/-!
# Weighting log branching factors by the degrees

A uniform application of Jensen's inequality over vertices
bounds the sum over oriented edges.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

def mass (G : SimpleGraph V) (S : Finset V) : ℝ :=
  ∑ x ∈ S, (deg G S x:ℝ)

def avg (G : SimpleGraph V) (S : Finset V) := mass G S / #S

lemma mass_eq (G : SimpleGraph V) (S : Finset V) :
    mass G S = 2 * (#(edges G S):ℝ) := by
  unfold mass
  exact_mod_cast handshake G S

lemma positive (s : S.Nonempty) : 0 < (#S:ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr s)

lemma mass_avg (G : SimpleGraph V) (s : S.Nonempty) :
    (#S:ℝ) * avg G S = mass G S := by
  rw [avg,mul_div_cancel₀ _ (positive s).ne']

lemma degree_two (f : Floor G S 2) (i : x ∈ S) :
    2 ≤ (deg G S x:ℝ) := by exact_mod_cast f x i

theorem avg_two (f : Floor G S 2) (s : S.Nonempty) :
    2 ≤ avg G S := by
  rw [avg,le_div_iff₀ (positive s),mul_comm]
  simpa only [mass,sum_const,nsmul_eq_mul] using
    sum_le_sum (s := S) (fun _ i => degree_two f i)

lemma mass_pos (f : Floor G S 2) (s : S.Nonempty) : 0 < mass G S := by
  rw [← mass_avg G s]
  exact mul_pos (positive s) (lt_of_lt_of_le (by norm_num) (avg_two f s))

theorem entropy_mean (f : Floor G S 2) (s : S.Nonempty) :
    mass G S * log (avg G S - 1) ≤ ∑ y ∈ S, entropy (deg G S y) := by
  have i := positive s
  have t := entropy_convex.map_sum_le (t := S) (p := fun x => (deg G S x:ℝ))
    (w := fun _ => (#S:ℝ)⁻¹) (fun _ _ => by positivity)
    (by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ i.ne'])
    (fun _ j => degree_two f j)
  simp only [smul_eq_mul,← mul_sum] at t
  rw [show (#S:ℝ)⁻¹ * (∑ x ∈ S, (deg G S x:ℝ)) = avg G S by
    rw [avg,mass,div_eq_inv_mul]] at t
  rw [← mass_avg G s,mul_assoc]
  exact (le_inv_mul_iff₀ i).mp t
#print axioms mass_eq
#print axioms avg_two
#print axioms mass_pos
#print axioms entropy_mean
end Bounds667.Growth
