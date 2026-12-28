import ErdosGraph3.Q3Turan
import ErdosGraph3.PackTransfer

/-!
# A linear cube bound in a logarithmically enlarged range, Erdős 567(i)

The parameter d may be as large as N^(2/5) log N / 15728640 for N ≥ 12m.
Compare the order of magnitude in Yi Yu, https://zenodo.org/records/24701824.
This file includes the reduction to the Boolean-vector cube, the extremal
bound and the application of weighted packing via its imports.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

open SimpleGraph Packing
variable {V W : Type*} [Fintype V] [Fintype W] {N d : ℕ}

lemma cube_upper_part (G : SimpleGraph V) (no : ¬ Q3 ⊑ G)
    (eq : Fintype.card V = N) (pos : 0 < N) :
    ∃ B : Finset V, N ≤ 2 * #B ∧ ∀ v ∈ B,
      ((N:ℝ)^((2:ℝ)/5)/512) * deg G B v ≤ 4*N := by
  obtain ⟨r,one,hN,_,p⟩ := root_window (X := N)
    (by exact_mod_cast show 1 ≤ N from pos)
  have e : (Fintype.card V:ℝ) = (r^24)^5 := by rw [eq,hN,← pow_mul]
  obtain ⟨B,sz,b⟩ := large_part e (one_le_pow₀ one) no
  rw [eq] at sz
  refine ⟨B,sz,?_⟩
  intro v hv
  rw [p,hN]
  linarith only [mul_le_mul_of_nonneg_left (b v hv) (by positivity : 0 ≤ r^48)]

lemma cube_window {r : ℝ} (ge : 65536 ≤ r) (hN : (N:ℝ) = r^120) :
    r^40 ≤ (N:ℝ)^((2:ℝ)/5)/512 ∧ (N:ℝ)^((2:ℝ)/5)/512 ≤ r^48 := by
  have one : 1 ≤ r := by linarith
  have rp : 0 ≤ r := by linarith
  have e : (N:ℝ)^((2:ℝ)/5) = r^48 := by
    rw [hN,← Real.rpow_natCast_mul rp]
    norm_num
  rw [e]
  have b : 512 ≤ r^8 := by linarith [le_self_pow₀ one (by decide : 8 ≠ 0)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left b (pow_nonneg rp 40)]
  · linarith [pow_nonneg rp 48]

theorem erdos_567_q3 (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 12 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (hd : 15728640*(d:ℝ) ≤ (N:ℝ)^((2:ℝ)/5) * log N) : Q3 ⊑ G ∨ H ⊑ Gᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨B,sz,red⟩ := cube_upper_part G no eq pos
  have res : Restricted G 4 3 :=
    restricted_of_missing le_rfl (fun pair => no (cube_inside.trans pair))
  have v := size_no_isolates H active
  exact transfer eq pos (by positivity) (by omega) edges sz red res low
    (by linarith only [hd]) (fun _ => cube_window)

#print axioms cube_upper_part
#print axioms erdos_567_q3
end Bounds567.Cube
