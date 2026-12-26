import ErdosGraph3.BooksBlocks

/-!
# Long intervals for the first gap

At r = 2 one can demand a fixed multiplicative interval of any ratio
strictly between one and two. The threshold at the start x can be any
nonnegative b(x) such that the series with terms b(x)/x converges.

The key feature is the zero loss in scale_two. No continuity estimate
for the two extremal functions is needed.
-/

noncomputable section
namespace Bounds600
open Finset Filter

def reach (a : ℝ) (x : ℕ) : ℕ := ⌊a*x⌋₊

private theorem length_bounds {m q : ℕ} (pos : 0 < q) (large : q ≤ m) :
    0 < m/q ∧ q*(m/q) ≤ m ∧ m ≤ 2*q*(m/q) := by
  have a : 0 < m/q := Nat.div_pos large pos
  have c := Nat.mod_lt m pos
  have d := Nat.div_add_mod m q
  have b := Nat.mul_le_mul_left q (show 1 ≤ m/q from a)
  rw [Nat.mul_one] at b
  exact ⟨a,Nat.mul_div_le _ _,by rw [Nat.mul_assoc]; omega⟩

theorem stretch {a : ℝ} (lo : 1 < a) (hi : a < 2) {b : ℕ → ℝ}
    (bp : ∀ i, 0 ≤ b i) (hf : Summable fun i : ℕ => b i / i) :
    ∃ᶠ x in atTop, Strong 2 b (reach a) x := by
  obtain ⟨q,hq⟩ := exists_nat_gt (2*a/(2-a))
  have pa : 0 < a := lt_trans zero_lt_one lo
  have da : 0 < 2-a := sub_pos.mpr hi
  have pq : 0 < q := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < 2*a/(2-a)).trans hq)
  have cut := (div_lt_iff₀ da).mp hq
  let f := fun i : ℕ => b i / i
  have fp : ∀ i, 0 ≤ f i := fun i => div_nonneg (bp _) (Nat.cast_nonneg _)
  let C := 4*(q:ℝ)
  have pc : 0 < C := by unfold C; positivity
  have pay := hf.mul_left C
  refine interval_criterion (r := 2) (by decide) (fun m => m/q) b (reach a)
    (Eventually.of_forall bp) (fun i => mul_nonneg pc.le (fp i)) pay ?_
  filter_upwards [eventually_ge_atTop q] with m hm
  obtain ⟨pl,lm,ml⟩ := length_bounds pq hm
  let l := m/q
  obtain ⟨x,mem,low⟩ := block_mean m pl f
  obtain ⟨left,right⟩ := mem_Ico.mp mem
  have mx : m+l ≤ x := left
  have xm : x < m+2*l := right
  have px : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have lq : (q:ℝ)*l ≤ m := by exact_mod_cast lm
  have ml' : (m:ℝ) ≤ 2*q*(l:ℝ) := by exact_mod_cast ml
  have xh : (x:ℝ) ≤ m+2*(l:ℝ) := by exact_mod_cast xm.le
  have bound : a*x ≤ 2*(m:ℝ) := by
    have z := mul_le_mul_of_nonneg_right cut.le (Nat.cast_nonneg (α := ℝ) l)
    linarith only [z,mul_le_mul_of_nonneg_left xh pa.le,mul_le_mul_of_nonneg_left lq da.le]
  have small : (x:ℝ) ≤ C*l := by
    have q1 : (1:ℝ) ≤ q := by exact_mod_cast pq
    unfold C
    linarith only [ml',xh,mul_le_mul_of_nonneg_right q1 (Nat.cast_nonneg (α := ℝ) l)]
  refine ⟨pl,x,mem,?_⟩
  intro y xy stop
  have bym : y ≤ 2*m := by
    have e : (y:ℝ) ≤ a*x :=
      (Nat.cast_le.mpr stop).trans (Nat.floor_le (by positivity))
    exact_mod_cast e.trans bound
  have yq : m/q ≤ y/q := Nat.div_le_div_right (show m ≤ y by omega)
  refine ⟨by omega,bym,?_⟩
  rw [damage_two,zero_add,← mul_sum]
  calc
    _ = (x:ℝ)*f x := (mul_div_cancel₀ _ px.ne').symm
    _ ≤ C*l*f x := mul_le_mul_of_nonneg_right small (fp _)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left low pc.le

#print axioms stretch
end Bounds600
