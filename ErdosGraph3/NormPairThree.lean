import ErdosGraph3.NormPairPadding
import ErdosGraph3.BalancedTwo

/-!
# The leading term for the three-by-three graph

A prime in a fixed proportional interval below the cube root
suffices. Together with the matrix upper bound this gives
the classical asymptotic with limiting coefficient 1/2.
-/

noncomputable section
namespace Bounds714.Norm
open Finset SimpleGraph
open scoped Classical

variable {n r t s k q : ℕ} {H : Finset (Finset (Fin n))}
  {G : SimpleGraph (Fin n)} {ε c x : ℝ}

open Filter Real Bounds1158
open scoped Topology

lemma window (h : c < 1/2) : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ 2*c < a^5 := by
  have l : 2*c < (1:ℝ)^5 := by linarith
  have g : Continuous (fun x : ℝ => x^5) := by fun_prop
  have z : Tendsto (fun x : ℝ => x^5) (𝓝[<] (1:ℝ)) (𝓝 ((1:ℝ)^5)) :=
    g.continuousWithinAt
  have u : ∀ᶠ x in 𝓝[<] (1:ℝ), (0:ℝ) < x :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
  obtain ⟨a,w,d,b⟩ := (u.and (eventually_mem_nhdsWithin.and
    (z.eventually (lt_mem_nhds l)))).exists
  exact ⟨a,w,d,b⟩

set_option maxHeartbeats 600000 in
theorem three_sharp : Sharp 3 := by
  intro c h
  obtain ⟨a,u,v,w⟩ := window h
  have g : Tendsto (fun n : ℕ => (n:ℝ)^((3:ℝ)⁻¹)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < (3:ℝ)⁻¹)).comp tendsto_natCast_atTop_atTop
  filter_upwards [g.eventually (Bounds766.PrimeWindow.primes_in_interval (by decide : 0 < 1)
    (by decide : Nat.Coprime 1 1) u v),
    (g.const_mul_atTop (sub_pos.mpr w)).eventually (eventually_ge_atTop 2)] with n i j
  obtain ⟨p,hp,_,lo,hi⟩ := i
  rw [one_mul] at hi
  have eq : ((n:ℝ)^((3:ℝ)⁻¹))^3 = n := by
    simpa using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α := ℝ) n) (by decide : (3:ℕ) ≠ 0)
  rw [Nat.cast_ofNat,show (2:ℝ)-1/3 = (3:ℝ)⁻¹*↑(5:ℕ) by norm_num,
    Real.rpow_mul_natCast (by positivity)]
  exact compare hp u lo hi eq j

theorem limit_three :
    Tendsto (fun n : ℕ => (exPair n 3:ℝ)/(n:ℝ)^((2:ℝ)-1/3)) atTop (𝓝 (1/2)) := by
  simpa only [Nat.cast_ofNat] using three_sharp.limit (by decide)

theorem erdos_714_three :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^((2:ℝ)-1/3) ≤ (exPair n 3:ℝ) := by
  simpa only [Nat.cast_ofNat] using three_sharp.erdos_714

theorem erdos_1158_two_three (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(target 2 3 - ε) ≤ (boxNumber n 2 3:ℝ) :=
  three_sharp.erdos_1158 e

#print axioms three_sharp
#print axioms limit_three
#print axioms erdos_714_three
#print axioms erdos_1158_two_three
end Bounds714.Norm
