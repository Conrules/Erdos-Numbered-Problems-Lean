import ErdosGraph3.PackHost

/-!
# From codegrees to the host moment

The sum of all two-step walk counts at a fixed vertex is at most D².
Off the diagonal a uniform codegree cap converts this to the required
sum of squares. The diagonal is charged separately.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D J M a : ℝ} {d t : ℕ} {w : V → ℝ} {P : Law B} {U : Finset V}

lemma incidence (G : SimpleGraph V) (B U : Finset V) :
    ∑ z ∈ B, (deg G U z : ℝ) = ∑ u ∈ U, (deg G B u : ℝ) := by
  have e (S : Finset V) (z : V) :
      (deg G S z : ℝ) = ∑ u ∈ S, (if G.Adj z u then (1 : ℝ) else 0) := by
    simp [deg,near]
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => ?_
  by_cases h : G.Adj z u
  · simp [h,h.symm]
  simp [h,show ¬ G.Adj u z from fun r => h r.symm]

lemma two_walks (dp : 0 < D) (red : ∀ z ∈ B, (deg G B z : ℝ) ≤ D)
    {v : V} (hv : v ∈ B) :
    ∑ z ∈ B, (deg G (near G B v) z : ℝ) ≤ D^2 := by
  rw [incidence]
  calc
    _ ≤ ∑ _u ∈ near G B v, D := sum_le_sum fun u hu => red u (near_subset hu)
    _ = (deg G B v : ℝ) * D := by rw [sum_const,nsmul_eq_mul]; rfl
    _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right (red v hv) dp.le

lemma host_of_pairs (size : (#B : ℝ) = n) (np : 0 < n) (dp : 0 < D)
    (red : ∀ z ∈ B, (deg G B z : ℝ) ≤ D) (spread : D^2 ≤ n*J)
    {k : ℝ} (kp : 0 ≤ k) (room : 1 + k ≤ J)
    (pairs : ∀ v ∈ B, ∀ z ∈ B, z ≠ v → (deg G (near G B v) z : ℝ) ≤ k) :
    Host G B n D J := by
  refine ⟨size,np,dp,red,spread,?_⟩
  intro v hv
  let c (z : V) := (deg G (near G B v) z : ℝ)
  have nn (z : V) : 0 ≤ c z := Nat.cast_nonneg _
  have self : c v ≤ D :=
    (Nat.cast_le.mpr (deg_mono G near_subset v)).trans (red v hv)
  have p : ∑ z ∈ B.erase v, c z ≤ D^2 :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset v B) (fun z _ _ => nn z)).trans
      (two_walks dp red hv)
  change ∑ z ∈ B, (c z)^2 ≤ _
  rw [← add_sum_erase _ _ hv]
  calc
    _ ≤ D^2 + ∑ z ∈ B.erase v, k * c z := by
      refine add_le_add (pow_le_pow_left₀ (nn v) self _) (sum_le_sum ?_)
      intro z hz
      rw [sq]
      exact mul_le_mul_of_nonneg_right (pairs v hv z (mem_erase.mp hz).2 (mem_erase.mp hz).1)
        (nn z)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left p kp,mul_le_mul_of_nonneg_right room (sq_nonneg D)]

#print axioms two_walks
#print axioms host_of_pairs
end Bounds567.Packing
