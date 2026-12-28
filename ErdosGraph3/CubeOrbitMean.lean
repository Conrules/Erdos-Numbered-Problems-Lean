import ErdosGraph3.CubeMean

/-!
# Averaging on the permutation orbit of a block

We use the uniform distribution on a single orbit of the swaps
in CubeOrbit. Its averaging kernel is symmetric. Against a function
constant on these orbits the average can be removed in an inner
product.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {B C x y z : Finset V}

/-- Constancy along a permutation orbit. -/
def Fixed (B : Finset V) (f : Finset V → ℝ) :=
  ∀ x y, Orbit B x y → f x = f y

theorem Orbit.unique (d : Disjoint B C) (g : Orbit B x y) (h : Orbit C x y) : x = y := by
  ext i
  by_cases e : i ∈ B
  · exact h.outside (disjoint_left.mp d e)
  · exact g.outside e

variable [Fintype V]

def fiber (B x : Finset V) := univ.filter fun y => Orbit B x y

@[simp] theorem mem_fiber : y ∈ fiber B x ↔ Orbit B x y := by simp [fiber]

theorem fiber_eq (h : Orbit B x y) : fiber B x = fiber B y := by
  ext z
  simp only [mem_fiber]
  exact ⟨fun t => h.symm.trans t,fun t => h.trans t⟩

theorem fiber_pos (B x : Finset V) : 0 < ((fiber B x).card : ℝ) := by
  exact_mod_cast card_pos.mpr (show (fiber B x).Nonempty from
    ⟨x,mem_fiber.mpr (Orbit.refl _ _)⟩)

def orbitMean (B : Finset V) (f : Finset V → ℝ) (x : Finset V) :=
  ((fiber B x).card : ℝ)⁻¹ * ∑ y ∈ fiber B x, f y

theorem orbit_fixed (B : Finset V) (f : Finset V → ℝ) : Fixed B (orbitMean B f) := by
  intro x y h
  simp only [orbitMean,fiber_eq h]

theorem orbit_nn {f : Finset V → ℝ} (h : ∀ x, 0 ≤ f x) (B x : Finset V) :
    0 ≤ orbitMean B f x :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => h _)

theorem orbit_le {f : Finset V → ℝ} {r : ℝ} (h : ∀ x, f x ≤ r) (B x : Finset V) :
    orbitMean B f x ≤ r := by
  have t := sum_le_sum (s := fiber B x) (fun y _ => h y)
  rw [sum_const,nsmul_eq_mul] at t
  exact (inv_mul_le_iff₀ (fiber_pos B x)).mpr t

theorem orbit_average (B : Finset V) (f : Finset V → ℝ) :
    (uniform V).E (orbitMean B f) = (uniform V).E f := by
  let w (x y : Finset V) : ℝ := if Orbit B x y then ((fiber B x).card : ℝ)⁻¹ else 0
  have sym (x y : Finset V) : w x y = w y x := by
    by_cases h : Orbit B x y
    · simp [w,h,h.symm,fiber_eq h]
    · have t : ¬ Orbit B y x := fun z => h z.symm
      simp [w,h,t]
  have r (x : Finset V) : ∑ y, w x y = 1 := by
    simp only [w,← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ (fiber_pos B x).ne'
  have e (x : Finset V) : orbitMean B f x = ∑ y, w x y * f y := by
    simp only [w,ite_mul,zero_mul,← sum_filter,orbitMean,fiber,mul_sum]
  have v : ∑ x, orbitMean B f x = ∑ x, f x := by
    simp_rw [e]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp_rw [fun x => sym x y]
    rw [← sum_mul,r,one_mul]
  simp only [Bounds934.Law.E,uniform,← mul_sum,v]

theorem orbit_inner (f : Finset V → ℝ) {g : Finset V → ℝ} (h : Fixed B g) :
    (uniform V).E (fun x => orbitMean B f x * g x) =
    (uniform V).E (fun x => f x * g x) := by
  rw [← orbit_average B (fun x => f x * g x)]
  apply (uniform V).congr
  intro x
  rw [orbitMean,orbitMean,mul_assoc,sum_mul]
  exact congrArg (_ * ·) (sum_congr rfl fun y hy => by rw [h x y (mem_fiber.mp hy)])

#print axioms orbit_average
#print axioms orbit_inner
end Bounds86
