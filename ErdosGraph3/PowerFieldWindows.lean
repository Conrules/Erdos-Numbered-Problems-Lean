import ErdosGraph3.PowerFieldHost
import ErdosGraph3.PrimeWindowIntervals

/-!
# Sharp lower coefficient with bounded common neighbourhoods

For any fixed positive integer t and any c below √t/2,
every sufficiently large order n admits a graph with at least
c n√n edges and no two distinct vertices with more than t
common neighbours. Use primes congruent to 1 modulo t.
-/

noncomputable section
namespace Bounds766.Powers
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Bounds766.Seven Bounds766.CosetGraph Filter Real
open scoped Topology ENat
variable {n p r t k : ℕ} {c a : ℝ}

lemma choose_window (ht : 0 < t) (h : c < √(t:ℝ)/2) :
    ∃ a : ℝ, 0 < a ∧ a < √(t:ℝ) ∧ 2*t*c < a^3 := by
  have l : 2*(t:ℝ)*c < (√(t:ℝ))^3 := by
    rw [pow_succ,sq_sqrt (by positivity)]
    linarith only [mul_lt_mul_of_pos_left h (show 0 < (t:ℝ) by positivity)]
  have g : Continuous (fun x : ℝ => x^3) := by fun_prop
  have z : Tendsto (fun x : ℝ => x^3) (𝓝[<] (√(t:ℝ))) (𝓝 ((√(t:ℝ))^3)) :=
    g.continuousWithinAt
  have u : ∀ᶠ x in 𝓝[<] (√(t:ℝ)), (0:ℝ) < x :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by positivity))
  obtain ⟨a,w,d,b⟩ := (u.and (eventually_mem_nhdsWithin.and
    (z.eventually (lt_mem_nhds l)))).exists
  exact ⟨a,w,d,b⟩

lemma order_fit (w : (p:ℝ) < √(t:ℝ)*√(n:ℝ)) : p^2 ≤ t*n := by
  have h := pow_le_pow_left₀ (by positivity) w.le 2
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)] at h
  exact_mod_cast h

lemma compare {m : ℕ} (ht : 0 < t) (ha : 0 < a)
    (big : 3*t ≤ (a^3-2*t*c)*√(n:ℝ)) (lo : a*√(n:ℝ) < p)
    (e : p^3 ≤ 2*t*m + 3*t*n) :
    c*n*√(n:ℝ) ≤ m := by
  have s := pow_le_pow_left₀ (by positivity) lo.le 3
  rw [mul_pow,show (3:ℕ) = 2+1 by decide,pow_succ (√(n:ℝ)),
    sq_sqrt (by positivity),show (2:ℕ)+1 = 3 by decide] at s
  have b : (p:ℝ)^3 ≤ 2*t*m + 3*t*n := by exact_mod_cast e
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2*t by positivity)
  linarith only [b,s,mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) n)]

theorem hosts (ht : 0 < t) (h : c < √(t:ℝ)/2) :
    ∀ᶠ n : ℕ in atTop, ∃ J : SimpleGraph (Fin n), PairCap J t ∧
      c*n*√(n:ℝ) ≤ J.edgeSet.ncard := by
  obtain ⟨a,u,v,w⟩ := choose_window ht h
  have lim : Tendsto (fun n : ℕ => (a^3-2*t*c)*√(n:ℝ)) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (sub_pos.mpr w)
  filter_upwards [lim.eventually (eventually_ge_atTop (3*(t:ℝ))),
    PrimeWindow.primes_sqrt ht (b := 1) (by simp) u v] with n hn e
  obtain ⟨p,pr,b,l,k⟩ := e
  obtain ⟨J,x,y⟩ := prime_size pr ht b (order_fit k)
  exact ⟨J,x,compare ht u hn l y⟩

#print axioms choose_window
#print axioms hosts
end Bounds766.Powers
