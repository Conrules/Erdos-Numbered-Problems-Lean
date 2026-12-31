import ErdosGraph3.RamseyDropsSpread

/-!
# Counting exceptions to the tripling comparison

An ε-drop forces over ε/16 of the first 2n indices to be
exceptions at tolerance ε/4. Thus density zero is sufficient.
-/

noncomputable section
namespace RamseyGaps.Drops
open Finset Real Filter RamseyGaps.Inverse RamseyGaps.Mesh
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

theorem many (p : 0 < n) (u : 0 < ε) (g : ε ≤ 1) (h : drop ε n) :
    ε/16 < fraction (ε/4) (2*n) := by
  let d := ⌊ε*n/8⌋₊
  have t : 0 < (n:ℝ) := Nat.cast_pos.mpr p
  have l : (d:ℝ) ≤ ε*n/8 := Nat.floor_le (by positivity)
  have v : d ≤ n := by
    rw [←Nat.cast_le (α := ℝ)]
    linarith only [l,mul_le_mul_of_nonneg_right g t.le,t]
  have r : Icc n (n+d) ⊆ exceptions (ε/4) (2*n) := by
    intro m i
    obtain ⟨a,b⟩ := mem_Icc.mp i
    have j : (m:ℝ) ≤ n+d := by exact_mod_cast b
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      spread p u h a (by omega) (by linarith only [j,l])⟩
  have w : (d:ℝ)+1 ≤ #(exceptions (ε/4) (2*n)) := by
    have y := card_le_card r
    rw [Nat.card_Icc,show n+d+1-n = d+1 by omega] at y
    exact_mod_cast y
  rw [fraction,lt_div_iff₀ (by positivity),Nat.cast_mul,Nat.cast_ofNat]
  have b : ε*n/8 < (d:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [w,b]

def rare : Prop := ∀ ε > (0:ℝ), Tendsto (fraction ε) atTop (𝓝 0)

lemma of_rare (h : rare) : NoDrop (slope diag) := by
  intro ε p
  let q := min ε 1
  have v : 0 < q := lt_min p one_pos
  have t := (h (q/4) (by positivity)).comp (multiple (by decide : 0 < (2:ℕ)))
  filter_upwards [t.eventually (gt_mem_nhds (by positivity : 0 < q/16)),eventually_gt_atTop 0]
    with n i j
  by_contra! w
  have b : drop q n := by
    unfold drop
    linarith only [w,show q ≤ ε from min_le_left _ _]
  exact (many j v (min_le_right _ _) b).not_ge i.le
#print axioms many
#print axioms of_rare
end RamseyGaps.Drops
