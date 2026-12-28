import ErdosGraph3.CubeThinning
import ErdosGraph3.CubeTerminal
import Mathlib.Tactic.FieldSimp

/-!
# Backward choice of all Ramsey sizes and tolerances

The terminal dimension controls the cost of unstable inputs. At
each step the outgoing tolerance is already fixed. First choose
a finite mesh at half this tolerance, then compute the required
input size, and only then pick the input tolerance. This order
avoids any assumption about the growth of covering numbers.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {M : Type*} [AddCommMonoid M] {D : Gauge M} {k N B m : ℕ} {ρ r : ℝ}

/-- The loss at level k+1 is 2⁻⁽ᵏ⁺¹⁾. The total loss is bounded
independently of the degree. -/
def allowance (k : ℕ) : ℝ := 9 - 1 / (2 : ℝ)^k

theorem allowance_le (k : ℕ) : allowance k ≤ 9 := sub_le_self _ (by positivity)

theorem allowance_nn (k : ℕ) : 0 ≤ allowance k := by
  have t : (1 : ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have e : (1 : ℝ) / 2^k ≤ 1 := (div_le_one (by positivity)).mpr t
  unfold allowance
  linarith

theorem allowance_step (k : ℕ) :
    (↑(2^(k+1) : ℕ) : ℝ) * allowance (k+1) =
      (↑(2^(k+1) : ℕ) : ℝ) * allowance k + 1 := by
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  simp only [allowance,pow_succ]
  field_simp
  ring

/-- An estimate at one exact cardinality, uniform in the ordered
alphabet of the coordinates and in the exterior bits. -/
def Gauge.Bound (D : Gauge M) (ρ : ℝ) (N B k m : ℕ) (r : ℝ) :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] {I : Finset V} {a : ArrayOf V M}
    {f : Rules V} {bad : ArrayOf V Prop},
    I.card = m → D.Layer k r I a → D.Stable ρ I a f bad →
    Blind I f → SquareFree I f →
    (∑ i ∈ I, credit N B f bad i) ≤ allowance k * I.card

theorem Gauge.Bound.next (e : D.Bound ρ N B k m r) (hr : 0 < r) (hm : 2 ≤ m) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ t : ℝ, 0 < t ∧ D.Bound ρ N B (k+1) n t := by
  obtain ⟨c,p,hp⟩ := D.mesh (r/2) (by positivity)
  let L := needShades k c m
  let R := 2^(k+1)
  let n := R * N * L + 2
  refine ⟨n,by unfold n; omega,r/2 / 2^n,by positivity,?_⟩
  intro V _ _ I a f bad card h s b q
  by_contra! high
  have hr' : 0 < (R : ℝ) := by unfold R; positivity
  have z := mul_lt_mul_of_pos_left high hr'
  have step : (R : ℝ) * allowance (k+1) = R * allowance k + 1 := allowance_step k
  rw [← mul_assoc,step,mul_sum] at z
  have top (i : V) (_ : i ∈ I) : (R : ℝ) * credit N B f bad i ≤ ((R * N : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (credit_le N B f bad i) hr'.le
  have w := many_large (M := L) top (mul_nonneg hr'.le (allowance_nn k))
    (by rw [card]; unfold n; omega) z
  rw [← card] at h
  obtain ⟨U,u,cu,t⟩ := mesh_set hr hp h (filter_subset _ _) w
  have ui := u.trans (filter_subset _ _)
  have y (x : Finset V) :
      (∑ i ∈ U, credit N B (pin U f x) (pinBad U bad x) i) ≤ allowance k * U.card :=
    e cu (t x) (s.pin ui x) (b.pin ui x) (q.pin ui x)
  have v := (uniform V).le y
  rw [mean_credit] at v
  have nu := card_pos.mp (show 0 < U.card by omega)
  have z := sum_lt_sum_of_nonempty nu (fun i hi =>
    (mul_lt_mul_iff_right₀ hr').mp (mem_filter.mp (u hi)).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at z
  exact v.not_gt z

theorem calibrate (D : Gauge M) (hρ : 0 < ρ) (pn : 0 < N) (p : 2 ≤ B)
    (u : N * limit 0 N ≤ B) (k : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ r : ℝ, 0 < r ∧ D.Bound ρ N B k m r := by
  induction k with
  | zero =>
    refine ⟨B,p,ρ / 2^B,by positivity,?_⟩
    intro V _ _ I a f bad size l s b q
    rw [show allowance 0 = 8 by norm_num [allowance]]
    exact s.terminal l (by positivity) (by rw [mul_div_cancel₀ _ (by positivity)]) pn u size b q
  | succ k ih =>
    obtain ⟨m,hm,r,hr,e⟩ := ih
    exact e.next hr hm

#print axioms Gauge.Bound.next
#print axioms calibrate
end Bounds86
