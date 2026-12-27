import ErdosGraph3.BoxWindow

/-!
# Choosing one upward bit crossing by Euclidean division

The possible levels v give numerator shifts separated by 2h.
At a crossing the initial residue modulo h is independent of v.
Taking a single quotient therefore identifies a separating level.
-/

namespace Bounds609.Box

theorem div_bounds (z : ℤ) {h : ℤ} (hp : 0 < h) :
    0 ≤ z % h ∧ z % h < h ∧ z % h + h * (z / h) = z :=
  ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,Int.emod_add_mul_ediv _ _⟩

theorem div_window {z w h : ℤ} (hp : 0 < h)
    (hl : h * (z/h) ≤ w) (hu : w < h * (z/h) + 2*h) :
    z/h ≤ w/h ∧ w/h ≤ z/h+1 := by
  have ⟨hl',hu',he⟩ := div_bounds w hp
  constructor
  · by_contra! hh
    have ht := mul_le_mul_of_nonneg_left (show w/h+1 ≤ z/h by omega) hp.le
    linarith
  · by_contra! hh
    have ht := mul_le_mul_of_nonneg_left (show z/h+2 ≤ w/h by omega) hp.le
    linarith

theorem phase {h y D : ℤ} (hp : 0 < h) (hl : -(2*h)*(y-1) ≤ D)
    (hu : D ≤ h) (z : ℤ) :
    ∃ v : ℤ, 0 ≤ v ∧ v < y ∧ ∀ p : ℤ,
      let U := z + 2*h*p
      U/h ≤ (U + D + 2*h*v)/h ∧ (U + D + 2*h*v)/h ≤ U/h + 1 := by
  have ⟨h0,h1,h2⟩ := div_bounds z hp
  let R := z % h + D
  let v := -(R / (2*h))
  have ⟨he,hf,hg⟩ := div_bounds R (by omega : 0 < 2*h)
  have hs : R % (2*h) = R + 2*h*v := by unfold v; linarith
  refine ⟨v,?_,?_,?_⟩
  · by_contra! hh
    have hb := mul_le_mul_of_nonneg_left (show v ≤ -1 by omega)
      (show 0 ≤ 2*h by omega)
    dsimp [R] at hs he
    linarith
  · by_contra! hh
    have hb := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*h by omega)
    dsimp [R] at hs hf
    linarith
  intro p
  let U := z + 2*h*p
  have hk : h * (U/h) = h * (z/h) + 2*h*p := by
    have ⟨a,b,c⟩ := div_bounds U hp
    have hv : U/h = z/h + 2*p := by
      by_contra hh
      rcases lt_or_gt_of_ne hh with hh|hh
      · have hb := mul_le_mul_of_nonneg_left (show U/h+1 ≤ z/h + 2*p by omega) hp.le
        unfold U at c hb
        linarith
      · have hb := mul_le_mul_of_nonneg_left (show z/h+2*p+1 ≤ U/h by omega) hp.le
        unfold U at c hb
        linarith
    rw [hv]
    ring
  exact div_window hp (by unfold U at *; unfold R at hs he; linarith)
    (by unfold U at *; unfold R at hs hf; linarith)

#print axioms phase
end Bounds609.Box
