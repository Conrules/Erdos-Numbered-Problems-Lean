import ErdosGraph3.CubeSelect

/-!
# Charging bias to the smaller of two conditional counts

At every orbit select the side with smaller expected hit count.
Selection is measurable on the orbit, so the two restricted
expectations add to the expectation of the minimum. This retains
the size of the obstruction, instead of just its presence.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V}

def hitAt (f : Rules V) (i a : V) (x : Finset V) :=
  i ∉ x ∧ a ∉ x ∧ f i x = 1 ∧ f i (insert a x) = 1

namespace Block
variable (A : Block I) (f : Rules V)

def mass (L x : Finset V) := ∑ a ∈ L, ind (hitAt f A.p a x)

theorem mass_nn (L x : Finset V) : 0 ≤ A.mass f L x :=
  sum_nonneg fun _ _ => ind_nn _

theorem mass_le (L x : Finset V) : A.mass f L x ≤ (L.card : ℝ) := by
  exact (sum_le_sum (s := L) (fun a _ => ind_le (hitAt f A.p a x))).trans_eq
    (by rw [sum_const,nsmul_eq_mul,mul_one])

variable [Fintype V]

def chooseLeft (x : Finset V) :=
  orbitMean A.axes (A.mass f A.lo) x ≤ orbitMean A.axes (A.mass f A.hi) x

theorem choose_fixed (x y : Finset V) (h : Orbit A.axes x y) :
    A.chooseLeft f x ↔ A.chooseLeft f y := by
  rw [chooseLeft,chooseLeft,orbit_fixed _ _ x y h,orbit_fixed _ (A.mass f A.hi) x y h]

def press (x : Finset V) :=
  min (orbitMean A.axes (A.mass f A.lo) x) (orbitMean A.axes (A.mass f A.hi) x)

theorem press_nn (x : Finset V) : 0 ≤ A.press f x :=
  le_min (orbit_nn (A.mass_nn f A.lo) _ _) (orbit_nn (A.mass_nn f A.hi) _ _)

theorem press_le (x : Finset V) : A.press f x ≤ (A.lo.card : ℝ) :=
  le_trans (min_le_left _ _) (orbit_le (A.mass_le f A.lo) _ _)

theorem choose_mass (L : Finset V) (hl : L ⊆ A.axes)
    (p : Finset V → Prop) (hp : ∀ x y, Orbit A.axes x y → (p x ↔ p y)) :
    (uniform V).E (fun x => (∑ a ∈ L, vote p a x) * lower f A.p x) ≤
      2 * (uniform V).E (fun x => orbitMean A.axes (A.mass f L) x * ind (p x)) := by
  have e : Fixed A.axes (fun x => ind (p x)) :=
    fun x y h => congrArg ind (propext (hp x y h))
  have b (a : V) (ha : a ∈ L) :
      (uniform V).E (fun x => vote p a x * lower f A.p x) ≤
        2 * (uniform V).E (fun x => ind (hitAt f A.p a x) * ind (p x)) := by
    have z (x : Finset V) : ind (hitAt f A.p a x) * ind (p x) =
        ind (hitAt f A.p a x ∧ p x) := by
      by_cases t : p x <;> simp [ind,t]
    simp_rw [z]
    exact selected f (A.axis (hl ha)).2 p _ (fun _ u h i r s => ⟨⟨i,u,r,s⟩,h⟩)
  rw [orbit_inner _ e]
  simp only [mass,sum_mul]
  rw [mean_sum L (fun a x => vote p a x * lower f A.p x),
      mean_sum L (fun a x => ind (hitAt f A.p a x) * ind (p x)),mul_sum]
  exact sum_le_sum b

theorem tally_press :
    (uniform V).E (fun x => A.tally (A.chooseLeft f) x * lower f A.p x) ≤
      2 * (uniform V).E (A.press f) := by
  have l := A.choose_mass f A.lo subset_union_left _ (A.choose_fixed f)
  have r := A.choose_mass f A.hi subset_union_right (fun x => ¬A.chooseLeft f x)
    (fun x y h => not_congr (A.choose_fixed f x y h))
  simp only [tally,add_mul,(uniform V).add]
  refine (add_le_add l r).trans_eq ?_
  rw [← mul_add,← (uniform V).add]
  apply congrArg (2 * ·)
  apply (uniform V).congr
  intro x
  by_cases e : A.chooseLeft f x
  · simp [ind,e,press,min_eq_left (show _ ≤ _ from e)]
  · have t := le_of_not_ge (show ¬_ ≤ _ from e)
    simp [ind,e,press,min_eq_right t]

def pressure (N : ℕ) (x : Finset V) := A.press f x / (N : ℝ)^2

theorem pressure_nn (N : ℕ) (x : Finset V) : 0 ≤ A.pressure f N x :=
  div_nonneg (A.press_nn f x) (sq_nonneg _)

theorem pressure_le {N : ℕ} (hp : 0 < N) (hl : A.lo.card = N^2) (x : Finset V) :
    A.pressure f N x ≤ 1 := by
  apply (div_le_iff₀ (by positivity : 0 < (N : ℝ)^2)).mpr
  simpa [hl] using A.press_le f x

theorem pressure_bias (hb : Blind I f) {N : ℕ} (hp : 0 < N)
    (hl : A.lo.card = N^2) (hr : A.hi.card = N^2) :
    (N : ℝ) * bias f A.p ≤ 4 * N * (uniform V).E (A.pressure f N) + 2 := by
  have t := A.tally_bias _ (A.choose_fixed f) hb hl hr
  have u := A.tally_press f
  have p : 0 < (N : ℝ) := by exact_mod_cast hp
  have z : (N : ℝ)^2 * (uniform V).E (A.pressure f N) = (uniform V).E (A.press f) := by
    rw [← (uniform V).left]
    exact (uniform V).congr (fun _ => mul_div_cancel₀ _ (pow_ne_zero _ p.ne'))
  apply (mul_le_mul_iff_right₀ p).mp
  linear_combination t + 2*u - 4*z

end Block

#print axioms Block.tally_press
#print axioms Block.pressure_bias
end Bounds86
