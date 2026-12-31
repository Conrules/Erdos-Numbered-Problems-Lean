import ErdosGraph3.RainbowCutScore

/-!
# Finding a negative square inside a positive rectangle

A single largest colour suffices. When the current excess
is high, that colour has size at least r times the entire
row count. Its square has a deficit proportional to the
number of columns removed, measured at the row scale.
-/

noncomputable section
namespace Bounds810.Cuts
open Finset SimpleGraph Filter
open scoped Classical

variable {X Y : Type*} {n : ℕ} {R : X → Y → Prop} {c : X → Y → Fin n}
  {A S D : Finset X} {B T C : Finset Y} {i : Fin n}
  {θ r μ ρ ε δ : ℝ}

lemma large_colour (t : 0 ≤ θ) (c : X → Y → Fin n)
    (h : 2*r*(#A:ℝ)*n < excess R θ A B) :
    ∃ i, r*(#A:ℝ) ≤ size R c A B i := by
  by_contra! u
  have w := sum_le_sum (s := univ) fun i _ => (u i).le
  rw [sum_size,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
  unfold excess at h
  linarith only [h,w,show 0 ≤ (1+θ)*(#A:ℝ)*#B by positivity]

lemma saving {a s : ℝ} (p : 0 ≤ θ) (q : 0 ≤ s)
    (big : 2 ≤ θ*r*a) (large : r*a ≤ s) :
    θ*r/2*a*s ≤ θ*s^2 - s := by
  linarith only [mul_le_mul_of_nonneg_right big q,
    mul_le_mul_of_nonneg_left large (mul_nonneg p q)]

theorem negative (t : 0 ≤ θ) (L : Latin R c)
    (big : 2 ≤ θ*r*#A) (h : 2*r*(#A:ℝ)*n < excess R θ A B) :
    ∃ (S : Finset X) (T : Finset Y), S ⊆ A ∧ T ⊆ B ∧ r*(#A:ℝ) ≤ #T ∧
      excess R θ S T + θ*r/2*(#A:ℝ)*#T ≤ 0 := by
  obtain ⟨i,e⟩ := large_colour t c h
  obtain ⟨a,b⟩ := L.dims A B i
  refine ⟨rows R c A B i,cols R c A B i,rows_sub,cols_sub,e.trans_eq b.symm,?_⟩
  rw [excess,a,b]
  linarith only [L.internal A B i,saving t (size_nn ..) big e]

#print axioms large_colour
#print axioms saving
#print axioms negative
end Bounds810.Cuts
