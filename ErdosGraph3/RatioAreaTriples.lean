import ErdosGraph3.RatioAreaUniform

/-!
# A planar density criterion for the existence question in Erdős 627

Test the profile log(P(3k))/3. The tests use the full square of pairs,
while the separate convergence test is only along powers of two.
-/

noncomputable section
namespace Bounds627.Area
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ} {H : ℕ → ℝ}

def triple (k : ℕ) := log (P (3*k))/3

lemma regular_triple : Regular triple := by
  intro n m _ i
  have t := log_increment (Nat.mul_le_mul_left 3 i)
  push_cast at t
  unfold triple
  linarith only [t]

lemma test (i : 0 < k) :
    log (P k) ≤ triple k + ε*k ↔
      Mesh.slope P k ≤ Mesh.slope P (3*k) + ε := by
  have p : 0 < (k:ℝ) := by exact_mod_cast i
  unfold triple Mesh.slope
  rw [Nat.cast_mul,Nat.cast_ofNat]
  field_simp

lemma tripling : Rare triple ↔ Mesh.NoDrop (Mesh.slope P) := by
  rw [criterion regular_triple]
  constructor
  · intro h ε p
    filter_upwards [h ε p,eventually_gt_atTop 0] with k v i
    exact (test i).mp v
  intro h ε p
  filter_upwards [h ε p,eventually_gt_atTop 0] with k v i
  exact (test i).mpr v

theorem dyadic (i : 0 ≤ r) :
    Tendsto Scale.normalized atTop (𝓝 ((r/log 2)^2)) ↔
    Mesh.Dyadic (Mesh.slope P) r ∧ Rare triple := by
  rw [Scale.dyadic i,tripling]

theorem erdos627_iff :
    (∃ L : ℝ, Tendsto Scale.normalized atTop (𝓝 L)) ↔
    (∃ r : ℝ, Mesh.Dyadic (Mesh.slope P) r) ∧ Rare triple := by
  change (∃ L : ℝ, Tendsto (fun n : ℕ =>
    maxChromaticCliqueRatio n / ((n:ℝ) / Real.logb 2 n ^ 2)) atTop (𝓝 L)) ↔ _
  rw [Scale.existence,tripling]
  constructor
  · rintro ⟨r,g⟩
    obtain ⟨d,n⟩ := Mesh.necessary (show Tendsto (Mesh.slope P) atTop (𝓝 r) from g)
    exact ⟨⟨_,d⟩,n⟩
  rintro ⟨⟨r,d⟩,n⟩
  exact ⟨r,(Mesh.criterion (Mesh.rising dual)).mpr ⟨d,n⟩⟩
#print axioms regular_triple
#print axioms tripling
#print axioms dyadic
#print axioms erdos627_iff
end Bounds627.Area
