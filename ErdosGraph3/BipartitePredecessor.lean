import ErdosGraph3.BipartiteRoot
import Mathlib.Data.Nat.Prime.Basic

/-!
# Colour counts one more than an odd prime power

The only square parameter from t=k up to t=4k−9 is t=k+1
when k−1 is an odd prime power or twice one. For k even
the earlier parity obstruction covers that exceptional value.
-/

namespace Bounds558
variable {k m p a t u : ℕ}

private theorem divides_side (hp : Nat.Prime p) (ho : p ≠ 2) (hu : 1 ≤ u)
    (h : p^a ∣ (u-1)*(u+1)) :
    p^a ∣ u-1 ∨ p^a ∣ u+1 := by
  by_cases h₁ : p ∣ u-1
  · have h₂ : ¬p ∣ u+1 := by
      intro h₂
      have h₃ : p ∣ 2 := by
        rw [show 2 = u+1-(u-1) by omega]
        exact Nat.dvd_sub h₂ h₁
      have := Nat.le_of_dvd (by decide) h₃
      have := hp.two_le
      omega
    exact Or.inl (((hp.coprime_iff_not_dvd.mpr h₂).pow_left a).dvd_of_dvd_mul_right h)
  exact Or.inr (((hp.coprime_iff_not_dvd.mpr h₁).pow_left a).dvd_of_dvd_mul_left h)

private theorem side_unique (hm : 2 ≤ m) (lo : m+1 ≤ t) (hi : t+5 ≤ 4*m)
    (e : t*m+1 = u*u) (side : m ∣ u-1 ∨ m ∣ u+1) : t = m+2 := by
  have a := root_upper (show 1 ≤ m by omega) hi e
  have b : m < u := by
    by_contra! q
    nlinarith [Nat.pow_le_pow_left q 2,Nat.mul_le_mul_right m lo]
  have v : u = m+1 := by
    rcases side with ⟨z,h⟩|⟨z,h⟩
    · rcases lt_trichotomy z 1 with hz|hz|hz
      · rw [show z = 0 by omega,mul_zero] at h; omega
      · rw [hz,mul_one] at h; omega
      · nlinarith [Nat.mul_le_mul_left m (show 2 ≤ z by omega),show u-1+1=u by omega]
    · rcases le_or_gt z 1 with hz|hz <;> nlinarith
  rw [v] at e
  exact Nat.eq_of_mul_eq_mul_right (show 0 < m by omega) (by nlinarith)

theorem square_prime_power (hm : 2 ≤ m) (lo : m+1 ≤ t) (hi : t+5 ≤ 4*m)
    (hp : Nat.Prime p) (ho : p ≠ 2) (h : m = p^a ∨ m = 2*p^a)
    (sq : IsSquare (t*m+1)) : t = m+2 := by
  obtain ⟨u,e⟩ := sq
  have hu : 1 ≤ u := by by_contra! q; nlinarith
  have hmul : (u-1)*(u+1) = t*m := by
    have h1 : u-1+1 = u := by omega
    nlinarith [congrArg (fun z => z*u) h1]
  apply side_unique hm lo hi e
  have hd : p^a ∣ (u-1)*(u+1) := by
    rw [hmul]
    apply dvd_mul_of_dvd_right
    rcases h with h|h <;> simp [h]
  have w := divides_side hp ho hu hd
  rcases h with h|h
  · rwa [h]
  have odd : Odd u := by
    by_contra hn
    obtain ⟨z,hz⟩ := Nat.not_odd_iff_even.mp hn
    rw [h,hz] at e
    have ht : 2*(t*p^a)+1 = 2*(2*z^2) := by linarith only [e]
    omega
  have cop : Nat.Coprime 2 (p^a) := Nat.coprime_two_left.mpr ((hp.odd_of_ne_two ho).pow)
  rw [h]
  obtain ⟨z,hz⟩ := odd
  exact w.imp (fun f => cop.mul_dvd_of_dvd_of_dvd (by omega) f)
    (fun f => cop.mul_dvd_of_dvd_of_dvd (by omega) f)

theorem upper_prime_predecessor (hk : 25 ≤ k) (ht : 1 ≤ t) (hr : t+9 ≤ 4*k)
    (hp : Nat.Prime p) (ho : p ≠ 2) (h : k = p^a+1) :
    Forces k 2 (t+1) (t*k^2+k) := by
  by_cases hn : t < k
  · exact upper_all (by omega) ht hn
  by_cases hw : IsSquare (t*(k-1)+1)
  · have r := square_prime_power (m := k-1) (a := a) (by omega)
      (by omega) (by omega) hp ho (Or.inl (by omega)) hw
    obtain ⟨z,hz⟩ := (show Odd (p^a) from (hp.odd_of_ne_two ho).pow)
    exact upper_even_odd (by omega) ⟨z+1,by omega⟩ ⟨z+1,by omega⟩
  exact upper_wide hk ht hr hw

#print axioms square_prime_power
#print axioms upper_prime_predecessor
end Bounds558
