import ErdosGraph3.BooksIntervals

/-!
# Harmonic divergence for fixed-ratio intervals

Every longer interval also supplies an interval of successful starts
for the shorter ratio, provided the target function is decreasing.
-/

noncomputable section
namespace Bounds600
open Filter Finset Real
open scoped Classical
variable {a c p C : ℝ} {b : ℕ → ℝ} {x : ℕ}

theorem full_block_mass (hc : 1 < c) (hx : 0 < x) (P : ℕ → Prop)
    (all : ∀ i : ℕ, x ≤ i → (i:ℝ) ≤ c*x → P i) :
    (c-1)/c ≤ ∑ i ∈ Icc x (reach c x), mass P i := by
  have pc := zero_lt_one.trans hc
  have px : (0:ℝ) < x := by positivity
  have sx : x ≤ reach c x := Nat.le_floor (le_mul_of_one_le_left px.le hc.le)
  have size : (c-1)*x ≤ (#(Icc x (reach c x)):ℝ) := by
    have u : c*x < (reach c x:ℝ)+1 := Nat.lt_floor_add_one _
    rw [Nat.card_Icc,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    linarith only [u]
  calc
    _ = (c-1)*x * (1/(c*x)) := by field_simp
    _ ≤ (#(Icc x (reach c x)):ℝ) * (1/(c*x)) := mul_le_mul_of_nonneg_right size (by positivity)
    _ = ∑ _i ∈ Icc x (reach c x), 1/(c*x) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨lo,up⟩ := mem_Icc.mp hi
      have ic : (i:ℝ) ≤ c*x := (Nat.cast_le.mpr up).trans (Nat.floor_le (by positivity))
      rw [mass,if_pos (all i lo ic)]
      exact one_div_le_one_div_of_le (by exact_mod_cast hx.trans_le lo) ic

theorem rich_many_blocks (hc : 1 < c) (P : ℕ → Prop)
    (many : ∃ᶠ x : ℕ in atTop, ∀ i : ℕ, x ≤ i → (i:ℝ) ≤ c*x → P i) : Rich P := by
  intro finite
  have pc := zero_lt_one.trans hc
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp finite ((c-1)/c)
    (div_pos (sub_pos.mpr hc) pc)
  obtain ⟨x,H,hx⟩ := (many.and_eventually (eventually_gt_atTop (s.sup id))).exists
  have d : Disjoint (Icc x (reach c x)) s := by
    refine disjoint_left.mpr fun i hi his => ?_
    exact hx.not_ge ((mem_Icc.mp hi).1.trans (le_sup (f := id) his))
  exact (hs _ d).not_ge ((full_block_mass hc (by omega) P H).trans (le_abs_self _))

theorem stretch_rich (lo : 1 < a) (hi : a < 2)
    (bp : ∀ i, 0 ≤ b i) (hf : Summable fun i : ℕ => b i / i)
    (dec : ∀ᶠ x in atTop, ∀ i ≥ x, b i ≤ b x) :
    Rich (Strong 2 b (reach a)) := by
  have pa := zero_lt_one.trans lo
  obtain ⟨c,hc,lt⟩ := exists_between (show 1 < 2/a from (one_lt_div pa).mpr hi)
  have pc := zero_lt_one.trans hc
  have upper : a*c < 2 := by rw [mul_comm]; exact (lt_div_iff₀ pa).mp lt
  have lower : 1 < a*c := lo.trans_le (le_mul_of_one_le_right pa.le hc.le)
  apply rich_many_blocks hc
  apply ((stretch lower upper bp hf).and_eventually dec).mono
  rintro x ⟨h,mono⟩ i xi ci y iy ye
  have bound : (y:ℝ) ≤ a*i := (Nat.cast_le.mpr ye).trans (Nat.floor_le (by positivity))
  have cap := bound.trans (mul_le_mul_of_nonneg_left ci pa.le)
  rw [← mul_assoc] at cap
  exact (mul_le_mul_of_nonneg_right (mono i xi) (Nat.cast_nonneg _)).trans_lt
    (h y (xi.trans iy) (Nat.le_floor cap))

theorem stretch_log_rich (lo : 1 < a) (hi : a < 2) (hp : 1 < p) (hc : 0 < C) :
    Rich (fun x => ∀ y : ℕ, x ≤ y → (y:ℝ) ≤ a*x →
      C*((threshold y 2:ℝ)-1)/(log x)^p <
        (threshold y 3:ℝ)-threshold y 2) := by
  let u := fun x => C*unitLog p x
  have hs : Summable fun i : ℕ => u i / i := by
    simpa only [u,mul_div_assoc] using (log_series hp).mul_left C
  have dec : ∀ᶠ x in atTop, ∀ i ≥ x, u i ≤ u x := by
    filter_upwards [eventually_gt_atTop 1] with x hx i hi
    exact mul_le_mul_of_nonneg_left (unit_decreases (zero_lt_one.trans hp) hx hi) hc.le
  apply (stretch_rich lo hi (fun i => mul_nonneg hc.le (unit_nonneg _ i)) hs dec).mono
  refine Eventually.of_forall fun x h y le ub => ?_
  have w := h y le (Nat.le_floor ub)
  rw [gap_cast,F_cast] at w
  unfold unitLog at w
  convert w using 1
  ring

#print axioms stretch_log_rich
end Bounds600
