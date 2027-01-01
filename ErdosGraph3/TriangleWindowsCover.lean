import ErdosGraph3.TriangleWindowsGrowth

/-!
# Simultaneous control on arbitrary intervals

Each window of length d contains a large gap. Charge a
window to one such gap, with at most d charges per index,
and subtract the indices exceeding the normalized budget t.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

def hits (m n d : ℕ) := (Icc m n).filter fun j => benchmark d ≤ gap j

def good (m n d : ℕ) (t : ℝ) := (hits m n d).filter fun j => cost j ≤ t

theorem cover (q : 1 ≤ m) (p : 1 ≤ d) (n : ℕ) :
    n + 2 ≤ m + d + #(hits m n d)*d := by
  let f (v : ℕ × ℕ) := v.1 - v.2
  have b : Ico m (n+2-d) ⊆ ((hits m n d) ×ˢ range d).image f := by
    intro k i
    obtain ⟨x,y⟩ := mem_Ico.mp i
    obtain ⟨j,l,u,h⟩ := window (q.trans x) p
    refine mem_image.mpr ⟨(j,j-k),mem_product.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨x.trans l,by omega⟩,h⟩,mem_range.mpr (by omega)⟩,?_⟩
    change j-(j-k) = k
    omega
  have e := (card_le_card b).trans card_image_le
  rw [Nat.card_Ico,card_product,card_range] at e
  omega

theorem simultaneous (q : 2 ≤ m) (r : 2 ≤ n) (p : 1 ≤ d) (u : 0 < t) :
    ((n:ℝ)+2-m-d-#(good m n d t)*d)*t ≤ (2*n-2)*d := by
  let A := (hits m n d).filter fun k => ¬cost k ≤ t
  have w : A ⊆ Icc 2 n := by
    intro k i
    obtain ⟨l,a⟩ := mem_Icc.mp (mem_filter.mp (mem_filter.mp i).1).1
    exact mem_Icc.mpr ⟨q.trans l,a⟩
  have v := count_le (h := t) r w fun k i => (not_le.mp (mem_filter.mp i).2).le
  have a : #(good m n d t) + #A = #(hits m n d) := Finset.card_filter_add_card_filter_not _
  have b := cover (by omega : 1 ≤ m) p n
  rw [← a] at b
  have z : (n:ℝ)+2 ≤ m+d+((#(good m n d t):ℝ)+#A)*d := by exact_mod_cast b
  linarith only [mul_le_mul_of_nonneg_right z u.le,
    mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α := ℝ) d)]

#print axioms cover
#print axioms simultaneous
end Bounds544
