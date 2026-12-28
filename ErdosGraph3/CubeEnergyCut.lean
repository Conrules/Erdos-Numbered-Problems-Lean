import ErdosGraph3.CubeCommon

/-!
# Charging a projection error in squared mean

Use the common projection for the cut and the original one for
the overlap. The two tests may differ sharply on a small set.
On that set a squared projection difference of at least 1/N²
accounts for the full cost of the pair.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {X : Finset V → Prop}
  {N K : ℕ} {f : Rules V} {i j : V} {P L : Finset (Finset V)}

theorem common_mass (p : ClosedMasks P) (a : 4 ≤ surplus N X f i) :
    2 ≤ (N : ℝ) * removedMass X (bright N P (restricted X f i)) := by
  let u := restricted X f i
  let D := bright N P u
  have e (x : Finset V) : (N : ℝ) * proj P u x ≤
      2 + (N : ℝ) * (ind (D x) * proj P u x) := by
    by_cases h : D x
    · rw [ind,if_pos h,one_mul]
      exact le_add_of_nonneg_left (by norm_num)
    · rw [ind,if_neg h,zero_mul,mul_zero,add_zero]
      exact le_of_not_gt h
  have t := (uniform V).mono e
  rw [(uniform V).left,p.total,(uniform V).add,(uniform V).const,(uniform V).left,
    p.inner (bright_agree Subset.rfl N u)] at t
  have b : 4 ≤ (N : ℝ) * (uniform V).E u := a.trans (sub_le_self _ (prob_nn _))
  have v : 2 ≤ (N : ℝ) * (uniform V).E (fun x => ind (D x) * u x) := by
    linarith only [b,t]
  exact v.trans (mul_le_mul_of_nonneg_left ((uniform V).mono fun _ =>
    mul_le_mul_of_nonneg_left (restricted_le _ _ _ _) (ind_nn _)) (Nat.cast_nonneg _))

theorem two_costs {x y z d : ℝ} (u : y ≤ z) (p : 0 ≤ z) (v : 0 ≤ d) (h : d ≤ 1) :
    ind (2 < x) * d ≤ d*z + (x-y)^2 := by
  by_cases e : 2 < x
  · rw [ind,if_pos e,one_mul]
    by_cases t : 1 ≤ z
    · exact (le_mul_of_one_le_right v t).trans (le_add_of_nonneg_right (sq_nonneg _))
    · have b : 1 ≤ x-y := by linarith
      exact (h.trans (one_le_pow₀ b)).trans (le_add_of_nonneg_left (mul_nonneg v p))
  · rw [ind,if_neg e,zero_mul]
    exact add_nonneg (mul_nonneg v p) (sq_nonneg _)

theorem LowCross.energy_cost (a : LowCross N K f i j L) (s : P ⊆ L)
    (p : FlatAt i X) (q : FlatAt j X) :
    (uniform V).E (fun x => ind (bright N P (restricted X f i) x) * restricted X f j x) ≤
    N * crossRate f i j L + (N : ℝ)^2 * tailEnergy (restricted X f i) P L := by
  let u := restricted X f i
  let D := bright N P u
  have v (x : Finset V) : ind (D x) * twin f j i x ≤
      (N : ℝ) * (twin f j i x * proj L (twin f i j) x) +
      (N : ℝ)^2 * (proj P u x - proj L u x)^2 := by
    have w := two_costs (x := (N : ℝ) * proj P u x)
      (mul_le_mul_of_nonneg_left (projected_twin a.closed a.right q f i x) (Nat.cast_nonneg N))
      (mul_nonneg (Nat.cast_nonneg _) (projected_twin_nn a.closed _ _ _ _))
      (ind_nn (f j x = 1 ∧ f j (toggle i x) = 1)) (ind_le _)
    rw [← mul_sub,mul_pow,mul_left_comm _ (N : ℝ)] at w
    exact w
  have d : FlatAt i D := a.left.bright s N _
  have t := weighted_twin p f j (w := fun x => ind (D x))
    (fun _ => ind_nn _) (fun x => congrArg ind (propext (d x)))
  have w := (uniform V).mono v
  rw [(uniform V).add,(uniform V).left,(uniform V).left,tail_sq s] at w
  exact t.trans w

theorem LowCross.energy_keep (a : LowCross N K f i j L) (n : 0 < N)
    (c : ClosedMasks P) (s : P ⊆ L)
    (p : FlatAt i X) (q : FlatAt j X) (w : 4 ≤ Bounds86.surplus N X f i)
    (v : (N : ℝ)^4 * tailEnergy (restricted X f i) P L ≤ 1) :
    Bounds86.surplus N X f j ≤
      Bounds86.surplus N (keep X (bright N P (restricted X f i))) f j := by
  rw [surplus_keep]
  have z := mul_le_mul_of_nonneg_left (a.energy_cost s p q) (sq_nonneg (N : ℝ))
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (N : ℝ))).mp
  linarith only [z,common_mass c w,a.small,v]

#print axioms common_mass
#print axioms LowCross.energy_keep
end Bounds86
