import ErdosGraph3.CubeWindowCross

/-!
# A margin converts a pointwise discrepancy into its square

We lower each coarse score by 1/N before testing it. Completing
the square then bounds the excess over any finer score by N/4
times the squared difference. Clipping at -1 and retaining zero
off the lower endpoints preserve this comparison.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window

variable {V : Type*} [LinearOrder V] [Fintype V] {I J : Finset V} {i : V}
  {f : Rules V} {N : ℕ}

def reduced (I : Finset V) (f : Rules V) (N : ℕ) : Scores V := fun i x =>
  if i ∈ x then 0 else max (-1) (score I f i x - (N : ℝ)⁻¹)

theorem reduced_valid (I : Finset V) (f : Rules V) (N : ℕ) :
    Soft.Valid I (reduced I f N) where
  bound i _ x := by
    unfold reduced
    split
    · norm_num
    apply abs_le.mpr
    refine ⟨le_max_left _ _,max_le (by norm_num) ?_⟩
    exact (sub_le_self _ (by positivity)).trans ((le_abs_self _).trans (norm I f i x))
  off i _ _ u := if_pos u
  swap i hi a ha b hb s x u v := by
    have ia : i ≠ a := s.elim (fun t => t.1.ne') (fun t => t.1.ne)
    have ib : i ≠ b := s.elim (fun t => t.2.ne') (fun t => t.2.ne)
    simp only [reduced,mem_insert,ia,ib,false_or,(valid I f).swap i hi a ha b hb s x u v]

theorem reduced_gain (h : Blind I f) (hi : i ∈ I) (p : 0 < N) :
    (N : ℝ) * bias f i ≤ N * Soft.gain (reduced I f N) i + 1 := by
  have u (x : Finset V) : score I f i x ≤ reduced I f N i x + (N : ℝ)⁻¹ * ind (i ∉ x) := by
    by_cases t : i ∈ x
    · simp [reduced,t,ind,(valid I f).off i hi x t]
    · rw [reduced,if_neg t,ind,if_pos t,mul_one]
      exact sub_le_iff_le_add.mp (le_max_right _ _)
  have w := (uniform V).mono u
  rw [(uniform V).add,(uniform V).left] at w
  have v := half_face i (fun _ => True) (fun _ => Iff.rfl)
  simp only [and_true,(uniform V).const,show ind True = 1 from if_pos trivial] at v
  rw [← gain h hi I,Soft.gain,Soft.gain]
  have t := mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul] at t
  linarith

def cost (I J : Finset V) (f : Rules V) (N : ℕ) (i : V) (x : Finset V) :=
  (N : ℝ)/4 * (score I f i x - score J f i x)^2

theorem cost_nn (I J : Finset V) (f : Rules V) (N : ℕ) (i : V) (x : Finset V) :
    0 ≤ cost I J f N i x := by unfold cost; positivity

theorem cost_bound (p : 0 < N) (v : i ∈ J) (I : Finset V) (f : Rules V) (x : Finset V) :
    reduced I f N i x ≤ score J f i x + cost I J f N i x := by
  have a := cost_nn I J f N i x
  by_cases u : i ∈ x
  · rwa [reduced,if_pos u,(valid J f).off _ v x u,zero_add]
  rw [reduced,if_neg u]
  refine max_le (((abs_le.mp (norm J f i x)).1).trans (le_add_of_nonneg_right a)) ?_
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (N : ℝ))).mp
  rw [mul_sub,mul_inv_cancel₀ (by positivity)]
  unfold cost
  linarith only [sq_nonneg ((N : ℝ)*(score I f i x - score J f i x)-2)]

def charge (I J : Finset V) (f : Rules V) (N : ℕ) (i j : V) (x : Finset V) :=
  (cost I J f N i x + cost I J f N i (toggle j x))/2

theorem charge_nn (I J : Finset V) (f : Rules V) (N : ℕ) (i j : V) (x : Finset V) :
    0 ≤ charge I J f N i j x :=
  div_nonneg (add_nonneg (cost_nn _ _ _ _ _ _) (cost_nn _ _ _ _ _ _)) (by norm_num)

theorem charge_mean (u : J ⊆ I) (f : Rules V) (N : ℕ) (i j : V) :
    (uniform V).E (charge I J f N i j) = N/4 * (power J f i - power I f i) := by
  have e (x : Finset V) : charge I J f N i j x =
      (2 : ℝ)⁻¹ * (cost I J f N i x + cost I J f N i (toggle j x)) := by
    rw [charge,div_eq_inv_mul]
  change (uniform V).E (fun x => charge I J f N i j x) = _
  simp only [e,(uniform V).left,(uniform V).add,mean_toggle]
  have a : (uniform V).E (cost I J f N i) = N/4 * (power J f i - power I f i) := by
    unfold cost
    rw [(uniform V).left,increment u]
  linarith only [a]

theorem hit_bound (p : 0 < N) (v : i ∈ J) (I : Finset V) (f : Rules V) (j : V)
    (x : Finset V) :
    Soft.hit (reduced I f N) i j x ≤
      Soft.hit (score J f) i j x + charge I J f N i j x := by
  have a := charge_nn I J f N i j x
  by_cases b : j ∈ x
  · rwa [Soft.hit,Soft.hit,if_pos b,if_pos b,zero_add]
  simp only [Soft.hit,if_neg b]
  refine max_le (add_nonneg (le_max_left _ _) a) ?_
  rw [charge,toggle,if_neg b]
  linarith only [cost_bound p v I f x,cost_bound p v I f (insert j x),
    le_max_right 0 ((score J f i x + score J f i (insert j x))/2)]

end Window

#print axioms Window.reduced_gain
#print axioms Window.cost_bound
#print axioms Window.charge_mean
#print axioms Window.hit_bound
end Bounds86
