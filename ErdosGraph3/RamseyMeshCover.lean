import ErdosGraph3.RamseyMeshGrid

/-!
# Bracketing an arbitrary order using two dilations

Every sufficiently large n lies just above some 3^j 2^i.
Also some 3^l n lies just below a power of two. The exponents j,l
are bounded independently of n.
-/

noncomputable section
namespace RamseyGaps.Mesh
open Filter Real
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

def bracket (z : ℝ) (J K n : ℕ) :=
  (∃ j ≤ J, ∃ i ≥ K, 3^j*2^i ≤ n ∧ (n:ℝ) < z*((3:ℝ)^j*2^i)) ∧
  (∃ j ≤ J, ∃ i ≥ K, 3^j*n ≤ 2^i ∧ (2:ℝ)^i < z*((3:ℝ)^j*n))

lemma cover (p : 1 < (3:ℝ)^a / 2^b) (w : (3:ℝ)^a / 2^b < z)
    (h : 2 < ((3:ℝ)^a / 2^b)^J)
    (l : (2:ℝ)^i ≤ n) (r : (n:ℝ) < 2^(i+1)) (k : K+b*J ≤ i) :
    bracket z (a*J) K n := by
  have y : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) l
  constructor
  · obtain ⟨j,g,s,t⟩ := grid p w h (by positivity) l
      (by rw [←pow_succ'];exact r.le)
    have v := Nat.mul_le_mul_left b g
    have e : (2:ℝ)^i = 2^(b*j)*2^(i-b*j) := by
      rw [←pow_add,Nat.add_sub_of_le (by omega)]
    rw [e] at s t
    refine ⟨a*j,Nat.mul_le_mul_left a g,i-b*j,by omega,?_,?_⟩
    · have u : (3:ℝ)^(a*j)*2^(i-b*j) ≤ n := by
        apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^(b*j) by positivity)
        linarith only [s]
      exact_mod_cast u
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ 2^(b*j) by positivity)
    linarith only [t]
  have m : (2:ℝ)^(i+1) ≤ 2*n := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left l (by norm_num)
  obtain ⟨j,g,s,t⟩ := grid p w h y r.le m
  rw [←pow_add] at s t
  exact ⟨a*j,Nat.mul_le_mul_left a g,b*j+(i+1),by omega,by exact_mod_cast s,t⟩

theorem covering (p : 1 < z) : ∃ J : ℕ, ∀ K, ∀ᶠ n in atTop, bracket z J K n := by
  obtain ⟨a,b,l,w⟩ := mesh p
  obtain ⟨J,g⟩ := pow_unbounded_of_one_lt 2 l
  refine ⟨a*J,fun K => ?_⟩
  filter_upwards [eventually_ge_atTop (2^(K+b*J):ℕ),eventually_gt_atTop (0:ℕ)] with n h q
  exact cover l w g (i := Nat.log 2 n)
    (by exact_mod_cast Nat.pow_log_le_self 2 q.ne')
    (by exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by decide) n)
    (Nat.le_log_of_pow_le (by decide) h)
#print axioms cover
#print axioms covering
end RamseyGaps.Mesh
