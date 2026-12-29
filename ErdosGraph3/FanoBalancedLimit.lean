import ErdosGraph3.FanoZarankiewicz
import ErdosGraph3.FanoLimit

/-!
# The balanced Zarankiewicz constant for K₃,₃ minus one edge

Here n counts the vertices in each part. The estimate on
common neighbors on one side gives the matching upper
coefficient 4/√7. The bipartite construction works on
7p² vertices per side, with arbitrary padding by isolates.
-/

noncomputable section
namespace Bounds766.Fano
open Finset SimpleGraph Bounds766.Squares Bounds766.Missing
open Filter
open scoped Topology ENat
open scoped Classical

variable {n p : ℕ} {c C : ℝ}

theorem zar_upper (n : ℕ) :
    (zar n:ℝ) ≤ 2*lead*n*Real.sqrt n + n := by
  let m : ℝ := zar n
  have e : 7*m^2 ≤ 16*(n:ℝ)^3+7*n*m := by
    unfold m
    exact_mod_cast zar_bound n
  let t := 2*lead*n*Real.sqrt n
  have eq : 7*t^2 = 16*(n:ℝ)^3 := by
    rw [show t = 2*lead*n*Real.sqrt n from rfl,mul_pow,mul_pow,mul_pow,
      lead_sq,Real.sq_sqrt (by positivity)]
    ring
  have ht : 0 ≤ t := by unfold t; have := lead_pos; positivity
  change m ≤ t + _
  by_contra! bad
  have z : 0 < m := by linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith only [e,eq,mul_lt_mul_of_pos_right bad z,
    mul_le_mul_of_nonneg_right bad.le ht,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ht]

lemma below (w : (p:ℝ) < lead/2*Real.sqrt n) : 7*p^2 ≤ n := by
  have t := pow_le_pow_left₀ (by positivity) w.le 2
  rw [mul_pow,div_pow,lead_sq,Real.sq_sqrt (by positivity)] at t
  exact_mod_cast (show 7*(p:ℝ)^2 ≤ n by linarith only [t])

lemma zar_window (h : c < 2*lead) :
    ∃ a : ℝ, 0 < a ∧ a < lead/2 ∧ c < 28*a^3 := by
  have f : 28*(lead/2)^3 = 2*lead := by
    rw [div_pow,pow_succ lead,lead_sq]
    ring
  have g : Continuous (fun t : ℝ => 28*t^3) := by fun_prop
  have t : Tendsto (fun t : ℝ => 28*t^3) (𝓝[<] (lead/2)) (𝓝 (2*lead)) := by
    conv_rhs => rw [← f]
    exact g.continuousWithinAt
  have u : ∀ᶠ t in 𝓝[<] (lead/2), (0:ℝ) < t :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (half_pos lead_pos))
  obtain ⟨a,w,z,d⟩ := (u.and (eventually_mem_nhdsWithin.and
    (t.eventually (lt_mem_nhds h)))).exists
  exact ⟨a,w,z,d⟩

theorem zar_eventual (h : c < 2*lead) :
    ∀ᶠ n : ℕ in atTop, c*n*Real.sqrt n ≤ zar n := by
  obtain ⟨a,u,v,w⟩ := zar_window h
  have t : Tendsto (fun n : ℕ => a*Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop u
  filter_upwards [t.eventually (eventually_gt_atTop 1400),
    PrimeWindow.primes_sqrt (q := 840) (b := 839) (by decide) (by decide) u v] with n hn e
  obtain ⟨p,pr,r,l,k⟩ := e
  have b : 1400 < p := by exact_mod_cast hn.trans l
  have z : 28*(p:ℝ)^3 ≤ zar n := by exact_mod_cast zar_lower pr b r (below k)
  have s := pow_le_pow_left₀ (by positivity) l.le 3
  rw [mul_pow,show (3:ℕ)=2+1 by decide,pow_succ (Real.sqrt n),
    Real.sq_sqrt (by positivity),show (2:ℕ)+1=3 by decide] at s
  linarith only [s,z,mul_le_mul_of_nonneg_right w.le
    (show (0:ℝ) ≤ n*Real.sqrt n by positivity)]

theorem zar_limit :
    Tendsto (fun n : ℕ => (zar n:ℝ)/(n*Real.sqrt n))
      atTop (𝓝 (4/Real.sqrt 7)) := by
  rw [show (4:ℝ)/Real.sqrt 7 = 2*lead by unfold lead; ring]
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro c h
    obtain ⟨a,u,v⟩ := exists_between h
    filter_upwards [eventually_gt_atTop (0:ℕ),zar_eventual v] with n hn t
    apply lt_of_lt_of_le u
    rw [le_div_iff₀ (by positivity),← mul_assoc]
    exact t
  intro c h
  have t : Tendsto (fun n : ℕ => (c-2*lead)*Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ),t.eventually (eventually_gt_atTop 1)] with n hn s
  rw [div_lt_iff₀ (by positivity)]
  have p : (0:ℝ) < n := by exact_mod_cast hn
  linarith only [zar_upper n,mul_lt_mul_of_pos_right s p,p]

#print axioms zar_upper
#print axioms zar_eventual
#print axioms zar_limit
end Bounds766.Fano
