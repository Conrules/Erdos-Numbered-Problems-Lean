import ErdosGraph3.OverlapEmbed

/-!
# Bilinear tests on red edges

Monitor the total weight on ordered red edges between two rows. A single
unclipped update has exactly zero drift in this quantity. Even simultaneous
updates need control only on common neighbours of adjacent red vertices.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {z i j : V}

def contact (G : SimpleGraph V) (B : Finset V) (w u : V → ℝ) :=
  ∑ i ∈ B, w i * mass (near G B i) u

lemma contact_eq (G : SimpleGraph V) (B : Finset V) (w u : V → ℝ) :
    contact G B w u = ∑ i ∈ B, ∑ j ∈ near G B i, w i * u j := by
  simp only [contact,mass,Finset.mul_sum]

lemma contact_swap (G : SimpleGraph V) (B : Finset V) (w u : V → ℝ) :
    contact G B w u = contact G B u w := by
  simp only [contact_eq,near,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases e : G.Adj i j
  · simp [e,e.symm,mul_comm]
  simp [e,show ¬ G.Adj j i from fun g => e g.symm]

lemma contact_mono {f g : V → ℝ} (p : ∀ i ∈ B, 0 ≤ w i ∧ w i ≤ f i)
    (q : ∀ i ∈ B, 0 ≤ u i ∧ u i ≤ g i) :
    contact G B w u ≤ contact G B f g := by
  simp only [contact_eq]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  obtain ⟨a,b⟩ := p _ hi
  obtain ⟨c,d⟩ := q _ (near_subset hj)
  exact mul_le_mul b d c (a.trans b)

lemma contact_row (P : Law B) (G : SimpleGraph V) (w u : V → ℝ) (z : V) :
    contact G B (P.row G w z) u =
      mass B (P.row G (fun i => w i * mass (near G B i) u) z) := by
  unfold contact mass
  apply sum_congr rfl
  intro i _
  unfold Law.row Law.raised
  split <;> ring

#print axioms contact_swap
#print axioms contact_mono
#print axioms contact_row
end Bounds567.Packing.Clipped
