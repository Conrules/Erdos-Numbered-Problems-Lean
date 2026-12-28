import ErdosGraph3.CubeAccount

/-!
# Ramsey descent with a fixed edit price

The comparison graph need not be square-free, and the
square-free graph need not have any state representation.
Both graphs are restricted on the same face throughout.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {M : Type*} [AddCommMonoid M] {D : Gauge M} {k N B m : ℕ} {θ ρ r : ℝ}

/-- An estimate at one exact cardinality, uniform in the ordered
alphabet of the coordinates and in the exterior bits. -/
def Gauge.Second (D : Gauge M) (θ ρ : ℝ) (N B k m : ℕ) (r : ℝ) :=
  ∀ {V : Type} [LinearOrder V] [Fintype V] {I : Finset V} {a : ArrayOf V M}
    {f g : Rules V} {bad : ArrayOf V Prop},
    I.card = m → D.Layer k r I a → D.Stable ρ I a g bad →
    Blind I f → Blind I g → SquareFree I f →
    (∑ i ∈ I, account θ N B f g bad i) ≤ allowance k * I.card

theorem Gauge.Second.next (ha : 0 < θ) (hb : 2*θ ≤ 1) (e : D.Second θ ρ N B k m r) (hr : 0 < r) (hm : 2 ≤ m) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ t : ℝ, 0 < t ∧ D.Second θ ρ N B (k+1) n t := by
  obtain ⟨c,p,hp⟩ := D.mesh (r/2) (by positivity)
  let L := needShades k c m
  let R := 2^(k+1)
  let n := R * N * L + 2
  refine ⟨n,by unfold n; omega,r/2 / 2^n,by positivity,?_⟩
  intro V _ _ I a f g bad card h s b c' q
  by_contra! high
  have hr' : 0 < (R : ℝ) := by unfold R; positivity
  have z := mul_lt_mul_of_pos_left high hr'
  have step : (R : ℝ) * allowance (k+1) = R * allowance k + 1 := allowance_step k
  rw [← mul_assoc,step,mul_sum] at z
  have top (i : V) (_ : i ∈ I) : (R : ℝ) * account θ N B f g bad i ≤ ((R * N : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (account_le ha hb N B f g bad i) hr'.le
  have w := many_large (M := L) top (mul_nonneg hr'.le (allowance_nn k))
    (by rw [card]; unfold n; omega) z
  rw [← card] at h
  obtain ⟨U,u,cu,t⟩ := mesh_set hr hp h (filter_subset _ _) w
  have ui := u.trans (filter_subset _ _)
  have y (x : Finset V) :
      (∑ i ∈ U, account θ N B (pin U f x) (pin U g x) (pinBad U bad x) i) ≤ allowance k * U.card :=
    e cu (t x) (s.pin ui x) (b.pin ui x) (c'.pin ui x) (q.pin ui x)
  have v := (uniform V).le y
  rw [mean_account] at v
  have nu := card_pos.mp (show 0 < U.card by omega)
  have z := sum_lt_sum_of_nonempty nu (fun i hi =>
    (mul_lt_mul_iff_right₀ hr').mp (mem_filter.mp (u hi)).2)
  rw [sum_const,nsmul_eq_mul,mul_comm] at z
  exact v.not_gt z

theorem calibrate_second (D : Gauge M) (hρ : 0 < ρ) (pn : 0 < N) (p : 2 ≤ B)
    (u : blockSize N ≤ B) (ha : 0 < θ) (hb : 2*θ ≤ 1) (hv : 1 ≤ (N : ℝ)*θ) (k : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ r : ℝ, 0 < r ∧ D.Second θ ρ N B k m r := by
  induction k with
  | zero =>
    refine ⟨B,p,ρ / 2^B,by positivity,?_⟩
    intro V _ _ I a f g bad size l s b c q
    rw [show allowance 0 = 8 by norm_num [allowance]]
    exact s.account l (by positivity) (by rw [mul_div_cancel₀ _ (by positivity)]) pn u ha hb hv size b c q
  | succ k ih =>
    obtain ⟨m,hm,r,hr,e⟩ := ih
    exact e.next ha hb hr hm

#print axioms Gauge.Second.next
#print axioms calibrate_second
end Bounds86
