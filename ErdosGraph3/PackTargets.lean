import ErdosGraph3.PackH5
import ErdosGraph3.PackForty
import ErdosGraph3.SizeGeneral

/-!
# Logarithmically larger target degeneracy in the H₅ problem

The ordinary greedy bound and the weighted theorem overlap. This gives an
explicit finite result with no unspecified lower cutoff on N.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} [Fintype V] [Fintype W] {N d : ℕ} {r : ℝ}

theorem h5_forty (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (one : 1 ≤ r) (size : (N:ℝ) = r^40)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 36 * #H.edgeFinset ≤ N)
    (volume : (#H.edgeFinset:ℝ) ≤ r^34)
    (low : Degenerate H univ d) (hd : 64*(d:ℝ) ≤ r^16 * log r) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  have rp : 0 < r := by linarith
  have pos : 0 < N := by
    have n : (0:ℝ) < N := by rw [size]; exact pow_pos rp 40
    exact_mod_cast n
  rcases le_total r 16384 with sm | large
  · apply erdos_567_h5 G H eq pos active edges low
    have e := forty_small one sm hd
    rw [← size] at e
    exact_mod_cast e
  · have s := forty_scale large volume hd
    rw [← size] at s
    have k := size_no_isolates H active
    exact erdos_567_h5_pack G H eq (by omega) s low

theorem erdos_567_h5_degeneracy (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 36 * #H.edgeFinset ≤ N)
    (volume : (#H.edgeFinset:ℝ) ≤ (N:ℝ)^((17:ℝ)/20))
    (low : Degenerate H univ d)
    (hd : 2560*(d:ℝ) ≤ (N:ℝ)^((2:ℝ)/5) * log N) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  obtain ⟨r,one,size,density,bound⟩ := root_forty (X := N)
    (by exact_mod_cast show 1 ≤ N from pos)
  rw [bound] at volume
  rw [density,size,Real.log_pow] at hd
  norm_num at hd
  exact h5_forty G H eq one size active edges volume low (by linarith only [hd])

#print axioms h5_forty
#print axioms erdos_567_h5_degeneracy
end Bounds567.Packing
