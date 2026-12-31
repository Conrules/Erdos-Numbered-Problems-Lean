import ErdosGraph3.BicliqueRowsWeight

/-!
# A linear inequality with an improved intercept

Split at the new threshold. Bound the total excess on the
exceptional set using its own quadratic inequality.
-/

noncomputable section
namespace Bounds560.Rows
open Finset Real Bounds560.Code
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ} {m n k : ℕ}

theorem local_bound (a : 8 ≤ r) (h : cap A X Y (r^4)) :
    edges A X Y - ((#X:ℝ)/4+1)*#Y ≤ (#X:ℝ) * level r + 3*r^9 := by
  have pr : 0 < r := by linarith
  let P := fun x => (#Y:ℝ)/4 + level r ≤ count A Y x
  let H := X.filter P
  let L := X.filter fun x => ¬P x
  have j := restrict h (show H ⊆ X from filter_subset _ _)
  have b := heavy a j (fun _ i => (mem_filter.mp i).2)
  have s := surplus j (by positivity)
  have l : edges A L Y ≤ (#L:ℝ) * ((#Y:ℝ)/4+level r) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun _ i => (lt_of_not_ge (mem_filter.mp i).2).le
  have e : edges A H Y + edges A L Y = edges A X Y :=
    sum_filter_add_sum_filter_not X P _
  have f : (#H:ℝ) + #L = #X := by
    exact_mod_cast card_filter_add_card_filter_not (s := X) P
  have v : (#H:ℝ) * (r^4 - level r) ≤ 3*r^9 := by
    have q : 0 ≤ (#H:ℝ)*r := by positivity
    unfold level
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg r),q]
  rw [←e,←f]
  linarith only [l,s,v]
#print axioms local_bound
end Bounds560.Rows
