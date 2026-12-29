import ErdosGraph3.SevenAsymPair

/-!
# Simultaneous choice of the two field orders

For any fixed a below √2/2 and above zero, place q above
a√n but below an intermediate multiple of √n. Put p above
twice this intermediate multiple and below √(2n).
Then 2q < p and pq ≤ n hold at once.
-/

noncomputable section
namespace Bounds766.Leading
open Finset SimpleGraph Real Bounds766.Seven Bounds766.FieldGraph
open Filter
open scoped ENat Topology
open scoped Classical

variable {n p q k l : ℕ} {a b c : ℝ}

def coeff := √2 / 2

lemma coeff_pos : 0 < coeff := by unfold coeff; positivity

lemma coeff_sq : coeff^2 = 1/2 := by
  rw [coeff,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma coeff_cubic : 2*coeff^3 = coeff := by
  rw [pow_succ,coeff_sq]
  ring

lemma choose_lower (h : c < coeff) : ∃ a : ℝ, 0 < a ∧ a < coeff ∧ c < 2*a^3 := by
  have g : Continuous (fun t : ℝ => 2*t^3) := by fun_prop
  have t : Tendsto (fun t : ℝ => 2*t^3) (𝓝[<] coeff) (𝓝 coeff) := by
    conv_rhs => rw [← coeff_cubic]
    exact g.continuousWithinAt
  have u : ∀ᶠ t in 𝓝[<] coeff, (0:ℝ) < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds coeff_pos)
  obtain ⟨a,w,z,d⟩ := (u.and (eventually_mem_nhdsWithin.and
    (t.eventually (lt_mem_nhds h)))).exists
  exact ⟨a,w,z,d⟩

lemma windows (u : 0 < a) (v : a < coeff) :
    ∀ᶠ n : ℕ in atTop, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 2*q < p ∧ p*q ≤ n ∧
      a * √(n:ℝ) < q := by
  obtain ⟨b,w,y⟩ := exists_between v
  have z := u.trans w
  filter_upwards [PrimeWindow.three_mod_four u w,
    PrimeWindow.three_mod_four (A := 2*b) (C := 2*coeff) (by positivity)
      (by linarith)] with n lo hi
  obtain ⟨q,hq,_,lq,rq⟩ := lo
  obtain ⟨p,hp,_,lp,rp⟩ := hi
  have small : (2:ℝ)*q < p := by linarith only [rq,lp]
  have top : (q:ℝ) ≤ coeff * √(n:ℝ) :=
    rq.le.trans (mul_le_mul_of_nonneg_right y.le (sqrt_nonneg _))
  have w : (p:ℝ)*q ≤ n := by
    apply (mul_le_mul rp.le top (Nat.cast_nonneg _) (by have := coeff_pos; positivity)).trans
    have t := sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    rw [show 2*coeff*√(n:ℝ)*(coeff*√(n:ℝ)) = 2*coeff^2*√(n:ℝ)^2 by ring,coeff_sq,t]
    norm_num
  exact ⟨p,q,hp,hq,by exact_mod_cast small,by exact_mod_cast w,lq⟩

#print axioms choose_lower
#print axioms windows
end Bounds766.Leading
