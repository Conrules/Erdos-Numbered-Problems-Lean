import ErdosGraph3.CubeSoft

/-!
# Pressure for real directional scores

Choose the side with lower conditional hit mass, observing only
the total number of ones in the block around the pivot. The
pressure is the smaller of the two conditional sums divided by
the number of witnesses on one side.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V}

namespace Block
variable (A : Block I) (f : Scores V)

def soft_mass (L x : Finset V) := ∑ a ∈ L, Soft.hit f A.p a x

theorem soft_mass_nn (L x : Finset V) : 0 ≤ A.soft_mass f L x :=
  sum_nonneg fun _ _ => Soft.hit_nn _ _ _ _

theorem soft_mass_le (h : Soft.Valid I f) (L x : Finset V) : A.soft_mass f L x ≤ (L.card : ℝ) := by
  exact (sum_le_sum (s := L) (fun a _ => h.hit_le A.pin a x)).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_one])

variable [Fintype V]

def soft_chooseLeft (x : Finset V) :=
  orbitMean A.axes (A.soft_mass f A.lo) x ≤ orbitMean A.axes (A.soft_mass f A.hi) x

theorem soft_choose_fixed (x y : Finset V) (h : Orbit A.axes x y) :
    A.soft_chooseLeft f x ↔ A.soft_chooseLeft f y := by
  rw [soft_chooseLeft,soft_chooseLeft,orbit_fixed _ _ x y h,orbit_fixed _ (A.soft_mass f A.hi) x y h]

def soft_press (x : Finset V) :=
  min (orbitMean A.axes (A.soft_mass f A.lo) x) (orbitMean A.axes (A.soft_mass f A.hi) x)

theorem soft_press_nn (x : Finset V) : 0 ≤ A.soft_press f x :=
  le_min (orbit_nn (A.soft_mass_nn f A.lo) _ _) (orbit_nn (A.soft_mass_nn f A.hi) _ _)

theorem soft_press_le (h : Soft.Valid I f) (x : Finset V) : A.soft_press f x ≤ (A.lo.card : ℝ) :=
  le_trans (min_le_left _ _) (orbit_le (A.soft_mass_le f h A.lo) _ _)

theorem soft_choose_mass (L : Finset V)
    (p : Finset V → Prop) (hp : ∀ x y, Orbit A.axes x y → (p x ↔ p y)) :
    (uniform V).E (fun x => (∑ a ∈ L, vote p a x) * f A.p x) ≤
      2 * (uniform V).E (fun x => orbitMean A.axes (A.soft_mass f L) x * ind (p x)) := by
  have e : Fixed A.axes (fun x => ind (p x)) :=
    fun x y h => congrArg ind (propext (hp x y h))
  have b (a : V) (_ha : a ∈ L) :
      (uniform V).E (fun x => vote p a x * f A.p x) ≤
        2 * (uniform V).E (fun x => Soft.hit f A.p a x * ind (p x)) := by
    exact Soft.chosen _ _ _ _
  rw [orbit_inner _ e]
  simp only [soft_mass,sum_mul]
  rw [mean_sum L (fun a x => vote p a x * f A.p x),
      mean_sum L (fun a x => Soft.hit f A.p a x * ind (p x)),mul_sum]
  exact sum_le_sum b

theorem soft_tally_press :
    (uniform V).E (fun x => A.tally (A.soft_chooseLeft f) x * f A.p x) ≤
      2 * (uniform V).E (A.soft_press f) := by
  have l := A.soft_choose_mass f A.lo _ (A.soft_choose_fixed f)
  have r := A.soft_choose_mass f A.hi (fun x => ¬A.soft_chooseLeft f x)
    (fun x y h => not_congr (A.soft_choose_fixed f x y h))
  simp only [tally,add_mul,(uniform V).add]
  refine (add_le_add l r).trans_eq ?_
  rw [← mul_add,← (uniform V).add]
  apply congrArg (2 * ·)
  apply (uniform V).congr
  intro x
  by_cases e : A.soft_chooseLeft f x
  · simp [ind,e,soft_press,min_eq_left (show _ ≤ _ from e)]
  · have t := le_of_not_ge (show ¬_ ≤ _ from e)
    simp [ind,e,soft_press,min_eq_right t]

def soft_pressure (N : ℕ) (x : Finset V) := A.soft_press f x / (N : ℝ)^2

theorem soft_pressure_nn (N : ℕ) (x : Finset V) : 0 ≤ A.soft_pressure f N x :=
  div_nonneg (A.soft_press_nn f x) (sq_nonneg _)

theorem soft_pressure_le (h : Soft.Valid I f) {N : ℕ} (hp : 0 < N) (hl : A.lo.card = N^2) (x : Finset V) :
    A.soft_pressure f N x ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (N : ℝ)^2)).mpr
  simpa [hl] using A.soft_press_le f h x

theorem softTally (p : Finset V → Prop) (h : ∀ x y, Orbit A.axes x y → (p x ↔ p y))
    (hb : Soft.Valid I f) {N : ℕ} (hl : A.lo.card = N^2) (hr : A.hi.card = N^2) :
    (N : ℝ)^2 * Soft.gain f A.p ≤
      2 * (uniform V).E (fun x => A.tally p x * f A.p x) + 2 * N := by
  have e (x : Finset V) :
      2 * ((N^2 : ℕ) : ℝ) * f A.p x ≤
        2 * (A.tally p x * f A.p x) + variation A.lo A.hi x := by
    have b : 2 * (((N^2 : ℕ) : ℝ) - A.tally p x) * f A.p x ≤
        variation A.lo A.hi x := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) (hb.bound _ A.pin x)).trans
      rw [abs_mul,abs_sub_comm,← abs_mul]
      exact A.tally_bound p h hl hr x
    linarith only [b]
  have b := (uniform V).mono e
  rw [(uniform V).left,(uniform V).add,(uniform V).left,Nat.cast_pow] at b
  unfold Soft.gain
  linear_combination b + variation_bound A.disj hl hr

theorem soft_pressure_bias (hb : Soft.Valid I f) {N : ℕ} (hp : 0 < N)
    (hl : A.lo.card = N^2) (hr : A.hi.card = N^2) :
    (N : ℝ) * Soft.gain f A.p ≤ 4 * N * (uniform V).E (A.soft_pressure f N) + 2 := by
  have t := A.softTally f _ (A.soft_choose_fixed f) hb hl hr
  have u := A.soft_tally_press f
  have p : 0 < (N : ℝ) := by exact_mod_cast hp
  have z : (N : ℝ)^2 * (uniform V).E (A.soft_pressure f N) = (uniform V).E (A.soft_press f) := by
    rw [← (uniform V).left]
    exact (uniform V).congr (fun _ => mul_div_cancel₀ _ (pow_ne_zero _ p.ne'))
  apply (mul_le_mul_iff_right₀ p).mp
  linear_combination t + 2*u - 4*z

end Block

#print axioms Block.soft_tally_press
#print axioms Block.soft_pressure_bias
end Bounds86
