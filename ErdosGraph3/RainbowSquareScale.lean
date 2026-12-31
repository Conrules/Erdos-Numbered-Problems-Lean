import ErdosGraph3.RainbowSquareSupport

/-!
# Estimating the number of occupied cells in a strip

Multiply the supporting-line estimate by the square
of the palette size. The result is affine in the number
of cells of a colour, so it can be summed exactly.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {N s L F ε : ℝ}

lemma scaled_support (p : 0 < N) (a : 0 ≤ s) (b : s ≤ N) :
    (1+slope (s/N))*(109/200*N*s - 13469/180000*N^2) ≤
      (1+slope (s/N))*s^2/2 + slope (s/N)*s*(N-s) := by
  set x := s/N
  have r : x*N = s := div_mul_cancel₀ _ p.ne'
  have h := support (x := x) (by unfold x; positivity) ((div_le_one p).mpr b)
  have e := mul_le_mul_of_nonneg_right h (sq_nonneg N)
  unfold supporting at e
  rw [← r]
  linarith only [e]

lemma per_colour (p : 0 < N) (a : 0 ≤ s) (b : s ≤ N) (t : 0 ≤ ε)
    (h : 2*L ≤ s^2+s+2*F) (k : (1+slope (s/N))*F ≤ s*(N-s)+ε*N^2) :
    L ≤ 91/200*N*s + 13469/180000*N^2 + s/2 + ε*N^2 := by
  have w := scaled_support p a b
  have u := slope_nn (x := s/N) (by positivity) ((div_le_one p).mpr b)
  have q : 0 < 1+slope (s/N) := by positivity
  apply le_of_mul_le_mul_left _ q
  linarith only [w,k,mul_nonneg u (mul_nonneg t (sq_nonneg N)),
    mul_le_mul_of_nonneg_left h q.le]

variable {X Y : Type} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A : Finset X} {B : Finset Y} {i j : Fin n}
  {g : ℝ → ℝ} {ε δ z : ℝ}

open Filter

lemma Extended.final_flank (h : Extended (profile 0) ε n) (t : Latin R c)
    (p : 0 < (n:ℝ)) (ha : #A = n) (hb : #B = n) (i : Fin n) :
    (1 + slope (size R c A B i / n)) * flank R c A B i ≤
      size R c A B i * (n - size R c A B i) + ε*n^2 := by
  have a := h t (rows R c A B i) (B \ cols R c A B i)
    ((card_le_card rows_sub).trans_eq ha) ((card_le_card sdiff_subset).trans_eq hb)
  obtain ⟨u,v⟩ := t.dims A B i
  have e : (#(B \ cols R c A B i) : ℝ) = (n:ℝ) - size R c A B i := by
    apply eq_sub_of_add_eq
    rw [← v,← Nat.cast_add,card_sdiff_add_card_eq_card cols_sub,hb]
  rw [u,e,sub_div,div_self p.ne'] at a
  exact a

lemma Extended.final_strip (h : Extended (profile 0) ε n) (t : Latin R c)
    (p : 0 < (n:ℝ)) (pe : 0 ≤ ε) (ha : #A = n) (hb : #B = n) (i : Fin n) :
    weight R (rows R c A B i) B ≤
      91/200*n*size R c A B i + 13469/180000*(n:ℝ)^2 + size R c A B i/2 + ε*n^2 := by
  have s : size R c A B i ≤ (n:ℝ) := by
    rw [← (t.dims A B i).1]
    exact Nat.cast_le.mpr ((card_le_card rows_sub).trans_eq ha)
  exact per_colour p (size_nn ..) s pe (t.strip i) (h.final_flank t p ha hb i)

#print axioms scaled_support
#print axioms per_colour
#print axioms Extended.final_flank
#print axioms Extended.final_strip
end Bounds810
