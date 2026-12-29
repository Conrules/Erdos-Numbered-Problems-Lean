import ErdosGraph3.PrimeWindowResidue

/-!
# Primes in every sufficiently large fixed-ratio interval

For any fixed coprime class b mod q and any fixed 0 < A < C,
each sufficiently large interval (Ax,Cx) contains a prime in
that class. The last two forms are adapted to the host orders
of the extremal graph constructions.
-/

noncomputable section
namespace Bounds766.PrimeWindow
open MeasureTheory Real Filter Set
open scoped Topology Classical

variable {q b : ℕ} {a : ZMod q} {A C : ℝ}

theorem interval [NeZero q] (ha : IsUnit a) (u : 0 < A) (v : A < C) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (p:ZMod q) = a ∧ A*x < p ∧ (p:ℝ) < C*x := by
  have w := u.trans v
  have r : 0 < (log C-log A)/2 := by linarith [log_lt_log u v]
  have g := tendsto_atTop_add_const_right atTop ((log A+log C)/2) tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0:ℝ),g.eventually (prime_log ha r)] with x hx h
  obtain ⟨p,pr,m,l⟩ := h
  obtain ⟨s,t⟩ := abs_lt.mp l
  have z : 0 < (p:ℝ) := by exact_mod_cast pr.pos
  refine ⟨p,pr,m,?_,?_⟩
  · rw [← log_lt_log_iff (by positivity) z,log_mul u.ne' hx.ne']
    linarith only [t]
  rw [← log_lt_log_iff z (by positivity),log_mul w.ne' hx.ne']
  linarith only [s]

theorem primes_in_interval (hq : 0 < q) (hb : b.Coprime q) (u : 0 < A) (v : A < C) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧ A*x < p ∧ (p:ℝ) < C*x := by
  let _ : NeZero q := ⟨hq.ne'⟩
  simpa only [ZMod.natCast_eq_natCast_iff] using
    interval ((ZMod.isUnit_iff_coprime b q).mpr hb) u v

theorem primes_sqrt (hq : 0 < q) (hb : b.Coprime q) (u : 0 < A) (v : A < C) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p ≡ b [MOD q] ∧
      A * √(n:ℝ) < p ∧ (p:ℝ) < C * √(n:ℝ) :=
  (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (primes_in_interval hq hb u v)

theorem three_mod_four (u : 0 < A) (v : A < C) :
    ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ A * √(n:ℝ) < p ∧ (p:ℝ) < C * √(n:ℝ) :=
  primes_sqrt (q := 4) (b := 3) (by decide) (by decide) u v

#print axioms primes_in_interval
#print axioms primes_sqrt
#print axioms three_mod_four
end Bounds766.PrimeWindow
