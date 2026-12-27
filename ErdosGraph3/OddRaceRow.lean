import ErdosGraph3.OddLinear
import ErdosGraph3.OddRace

/-!
# A joint bound on the row moment

Earlier events reduce the corresponding factors of the product.
The exact finite telescoping identity replaces 3 by 35/13 in
the exponential moment, keeping the same endpoint allowance.
-/

namespace Bounds609.Race
open Real Finset Sharp
open Sample (avg avg_zero_le avg_sum avg_mono avg_prod den den_pos)
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
  {L : ℕ} {ε : ℝ} (hL : 0 < L) (hl : 7/4 * (Fintype.card V:ℝ) ≤ ε * L)
  {μ : V → ℝ} (hμ : ∀ z, 0 ≤ μ z)

include hL hμ in
theorem winner (w : V) (s : Fin L) (hw : 0 < μ w) (E : Finset (V × Fin L))
    (hp : ∀ e ∈ E, 0 < μ e.1) (ht : ∀ e ∈ E, time μ e ≤ time μ (w,s)) :
    ∏ z, avg (part μ w s z) ≤ exp (1/4) / L *
      ∏ z ∈ univ.erase w, credit (7/4) (13/35) E z := by
  have h1 : avg (part μ w s w) = exp (1/4) / L := by simp [avg,part]
  rw [← mul_prod_erase _ _ (mem_univ w),h1]
  refine mul_le_mul_of_nonneg_left (prod_le_prod
    (fun z _ => avg_zero_le (part_nn _ _ _ z)) ?_) (by positivity)
  intro z hz
  have hn := (mem_erase.mp hz).1
  have he : part μ w s z = fun j => factor (μ z * den s / μ w) (den j) := by
    funext j
    simp [part,hn]
  rw [he]
  exact linear_factor hL (div_nonneg (mul_nonneg (hμ z) (den_pos _).le) hw.le)
    (count_time μ hμ E w s hw hp ht z) (by simpa using card_le_univ (earlier E z))

variable [Nonempty V]

include hL hl hμ in
theorem row (h : ∃ z, 0 < μ z) :
    avg (fun ξ : V → Fin L => exp (score μ ξ)) ≤ 35/13 * exp (1/4+ε) := by
  let F := univ.filter (fun z => 0 < μ z)
  let S := F ×ˢ (univ : Finset (Fin L))
  let p := fun e : V × Fin L => ∏ z, avg (part μ e.1 e.2 z)
  have hs : ∀ e ∈ S, 0 < μ e.1 := fun e he =>
    (mem_filter.mp (mem_product.mp he).1).2
  have hb := total μ S hs p hL (C := 7/4) (D := 13/35) (A := exp (1/4))
    (by norm_num) (by norm_num) (by norm_num) (by positivity) hl (winner hL hμ)
  refine (avg_mono (win μ h)).trans ?_
  refine le_trans (b := ∑ e ∈ S, p e) ?_ ?_
  · unfold S p
    rw [sum_product,avg_sum]
    refine sum_le_sum fun w _ => ?_
    rw [avg_sum]
    exact sum_le_sum fun s _ => (avg_prod (part μ w s)).le
  rw [exp_add]
  exact hb.trans_eq (by ring)

#print axioms row
end
end Bounds609.Race
