import ErdosGraph3.SevenAsymLower

/-!
# Erdős 766. The nine-edge minimum and the punctured cube have the same leading term

Both limits are taken over all positive integer orders tending
to infinity. In particular, there is no restriction to orders
built from fields in characteristic two.
-/

noncomputable section
namespace Bounds766.Leading
open Finset SimpleGraph Real Bounds766.Seven Bounds766.FieldGraph
open Filter
open scoped ENat Topology
open scoped Classical

variable {n p q k l : ℕ} {a b c : ℝ}

def normed (f : ℕ → ℕ) (n : ℕ) := (f n:ℝ)/((n:ℝ) * √(n:ℝ))

lemma sqrt_large : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma cap_small (h : coeff < c) :
    ∀ᶠ n : ℕ in atTop, Seven.cap n < c*n * √(n:ℝ) := by
  have t := tendsto_sqrt_atTop.comp sqrt_large
  have s := t.const_mul_atTop (show 0 < c-coeff by linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ),t.eventually (eventually_gt_atTop 5),
    s.eventually (eventually_gt_atTop 2)] with n hn u v
  change 5 < √(√(n:ℝ)) at u
  change 2 < (c-coeff) * √(√(n:ℝ)) at v
  have d := mul_lt_mul_of_pos_right v (show 0 < √(√(n:ℝ)) by positivity)
  rw [mul_assoc (c-coeff),← sq,sq_sqrt (sqrt_nonneg _)] at d
  have e : coeff * √(n:ℝ) + (√(√(n:ℝ))+9/2) < c * √(n:ℝ) := by
    linarith only [u,d]
  unfold Seven.cap
  unfold coeff at e
  linarith only [mul_lt_mul_of_pos_right e (show (0:ℝ) < n by positivity)]

lemma squeeze {f : ℕ → ℕ}
    (low : ∀ c : ℝ, c < coeff → ∀ᶠ n : ℕ in atTop, c*n * √(n:ℝ) ≤ f n)
    (up : ∀ n, (f n:ℝ) ≤ Seven.cap n) : Tendsto (normed f) atTop (𝓝 coeff) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro c h
    obtain ⟨a,w,v⟩ := exists_between h
    filter_upwards [eventually_gt_atTop (0:ℕ),low a v] with n hn t
    apply lt_of_lt_of_le w
    rw [normed,le_div_iff₀ (by positivity),← mul_assoc]
    exact t
  intro c h
  filter_upwards [eventually_gt_atTop (0:ℕ),cap_small h] with n hn t
  rw [normed,div_lt_iff₀ (by positivity),← mul_assoc]
  exact lt_of_le_of_lt (up n) t

theorem erdos_766_nine :
    Tendsto (fun n : ℕ => ((minExtremalNumber n 7 9).toNat:ℝ) / (n * √(n:ℝ)))
      atTop (𝓝 (√2/2)) :=
  squeeze (f := fun n => (minExtremalNumber n 7 9).toNat) (fun _ h => nine_lower h) nine_upper

theorem corner_limit :
    Tendsto (fun n : ℕ => (extremalNumber n corner:ℝ)/(n * √(n:ℝ)))
      atTop (𝓝 (√2/2)) := by
  apply squeeze (f := fun n => extremalNumber n corner) _ extremal_corner
  intro c h
  filter_upwards [nine_lower h] with n w
  obtain ⟨G,_,m⟩ := minimum n (k := 7) (l := 9) (by decide)
  rw [← m,ENat.toNat_natCast] at w
  have v : extremalNumber n G ≤ extremalNumber n corner := by
    exact_mod_cast m.le.trans (by_pattern _ corner_size)
  exact w.trans (by exact_mod_cast v)

#print axioms cap_small
#print axioms erdos_766_nine
#print axioms corner_limit
end Bounds766.Leading
