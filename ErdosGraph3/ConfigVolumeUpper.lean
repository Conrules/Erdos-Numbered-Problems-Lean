import ErdosGraph3.ConfigVolumeBalanced

/-!
# A polynomial saving below the product bound

When s is at most the balanced product, a complete r-partite
box with at least v slots forces the configuration. This gives
an explicit power saving for q = max(2,⌈v/r⌉).
-/

noncomputable section
namespace Bounds1157.Volume
open Finset Filter Bounds1158 Bounds1157.Sample
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {ι : Fin r × Fin q ↪ V} {D : Fin r → Finset (Fin q)} {U : Finset V}

theorem forced (p : 0 < r) (w : v ≤ r*q) (z : s ≤ volume r v)
    (h : ContainsBox H r q) : Contains H v s := by
  by_cases i : v/r+1 ≤ q
  · obtain ⟨ι,d⟩ := h
    obtain ⟨D,e,g⟩ := realize p i ι
    refine ⟨region ι D,e,z.trans (g.ge.trans (card_le_card ?_))⟩
    intro f m
    refine mem_filter.mpr ⟨?_,support m⟩
    obtain ⟨y,_,rfl⟩ := mem_image.mp m
    exact d y
  have e : v = r*q := le_antisymm w
    ((Nat.mul_le_mul_left r (by omega : q ≤ v/r)).trans (by
      have := Nat.mod_add_div v r
      omega))
  subst v
  have a : s ≤ q^r := by simpa [volume,Nat.mul_div_cancel_left _ p] using z
  obtain ⟨X,b,c⟩ := box_config h
  exact ⟨X,b,a.trans c⟩

theorem le_boxes (p : 0 < r) (w : v ≤ r*q) (z : s ≤ volume r v) (n : ℕ) :
    ex n r v s ≤ boxNumber n r q := by
  apply Finset.sup_le
  intro H m
  obtain ⟨a,b⟩ := mem_filter.mp m
  exact Finset.le_sup (f := card) (mem_filter.mpr ⟨a,fun i => b (forced p w z i)⟩)

theorem power_upper (p : 2 ≤ r) (w : v ≤ r*q) (b : 2 ≤ q) (z : s ≤ volume r v)
    (i : 2^q ≤ n) :
    (r.factorial:ℝ)*ex n r v s ≤
      (1 + q/(n:ℝ)^((q:ℝ)⁻¹))*(n:ℝ)^(target r q) := by
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_boxes (by omega) w z n))
    (Nat.cast_nonneg _)).trans (Bounds1158.upper b p i)

#print axioms forced
#print axioms le_boxes
#print axioms power_upper
end Bounds1157.Volume
