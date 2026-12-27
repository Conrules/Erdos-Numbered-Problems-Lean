import ErdosGraph3.BoxUniform

/-!
# Doubling the baseline cost by a relative increment 1/B

The block estimate is used only between 4B² and 8B². Below 4B²
the two processes have the same children and the factor two
propagates to the root without loss.
-/

namespace Bounds609.Box
variable {B M W m : ℕ}

theorem band (hb : 3 ≤ B) (hw : 2^(20*B) ≤ M)
    (hp : 0 < M) (he : (B+1)*M ≤ B*W) (hl : 4*B^2 ≤ m) (hu : m ≤ 8*B^2) :
    2*Z M m ≤ Z W m := by
  have hB : 0 < B := by omega
  let u := m/B-2
  have hlo : 4*B ≤ m/B := (Nat.le_div_iff_mul_le hB).mpr (by nlinarith)
  have hlt : m < (m/B+1)*B := (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_succ_self _)
  have h1 : 0 < u := by unfold u; omega
  have h2 : 3*B ≤ u := by unfold u; omega
  have hv : B*(u+2) ≤ m := by
    rw [show u+2 = m/B by unfold u; omega]
    exact Nat.mul_div_le _ _
  have hv' : m ≤ (B+1)*u := by
    rw [show m/B+1 = u+3 by unfold u; omega] at hlt
    nlinarith
  have hg := (Blocks.original hB he).uniform hp (2*B) u h1
  have hh := Z_reserve hb hw (show 0 < B*(u+2) by positivity) (hv.trans hu)
  have hh' := hh.trans (Nat.le_mul_of_pos_left _ hB)
  have hh'' : 2*Z M (B*(u+2)) ≤ Z W ((B+1)*u) := by
    apply Nat.le_of_mul_le_mul_left _ hB
    linarith only [hg,hh']
  exact (Nat.mul_le_mul_left 2 (Z_anti M (by positivity) hv)).trans
    (hh''.trans (Z_anti W (by nlinarith) hv'))

theorem doubling (hb : 3 ≤ B) (hw : 2^(20*B) ≤ M)
    (hp : 4*B^2 ≤ M) (he : (B+1)*M ≤ B*W)
    (hm : 0 < m) (hu : m ≤ 8*B^2) :
    2*Z M m ≤ Z W m := by
  have hl : M ≤ W := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ (Nat.le_succ B)).trans he) (by omega)
  induction h : 4*B^2-m using Nat.strong_induction_on generalizing m with
  | h k ih =>
    rcases le_or_gt (4*B^2) m with hi|hi
    · exact band hb hw (by have := linear_pow (20*B); omega) he hi hu
    rw [Z_eq hm (by omega : m < M),Z_eq hm (by omega : m < W),mul_add]
    exact Nat.add_le_add (ih _ (by omega) (by omega) (by omega) rfl)
      (ih _ (by omega) (by omega) (by omega) rfl)

#print axioms doubling
end Bounds609.Box
