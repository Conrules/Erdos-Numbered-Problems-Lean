import ErdosGraph3.CubeDenseCurve

/-!
# A parity projection with a uniform image

Partition the coordinates into nonempty classes and take the
parity on each class. Every toggle downstairs lifts to a
toggle upstairs, so every fiber has the same probability.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Shape

variable {V W : Type*} [LinearOrder V] [LinearOrder W] [Fintype V] [Fintype W]
  {a : V → W} {f : Rules W} {i j : V} {x : Finset V}

def project (a : V → W) (x : Finset V) :=
  univ.filter fun j => (x.filter fun i => a i = j).card % 2 = 1

omit [Fintype V] in
theorem project_insert (a : V → W) (e : i ∉ x) :
    project a (insert i x) = toggle (a i) (project a x) := by
  ext j
  by_cases u : j = a i
  · subst j
    rw [mem_toggle_self,project,project,mem_filter,mem_filter,filter_insert,if_pos rfl,
      card_insert_of_notMem (fun h => e (mem_filter.mp h).1)]
    simp only [mem_univ,true_and]
    omega
  rw [toggle_other u,project,project,mem_filter,mem_filter,filter_insert,if_neg (Ne.symm u)]

omit [Fintype V] in
theorem project_toggle (a : V → W) (i : V) (x : Finset V) :
    project a (toggle i x) = toggle (a i) (project a x) := by
  by_cases h : i ∈ x
  · have u := project_insert a (notMem_erase i x)
    rw [insert_erase h] at u
    rw [toggle,if_pos h,u,toggle_twice]
  rw [toggle,if_neg h,project_insert a h]

def weight (a : V → W) (y : Finset W) :=
  (uniform V).E fun x => ind (project a x = y)

theorem weight_constant (e : Function.Surjective a) (y : Finset W) :
    weight a y = weight a ∅ := by
  induction y using Finset.induction_on with
  | empty => rfl
  | @insert j y z ih =>
    obtain ⟨i,rfl⟩ := e j
    rw [← ih,weight,weight,← mean_toggle i (fun x => ind (project a x = insert (a i) y))]
    refine (uniform _).congr fun x => ?_
    rw [project_toggle,← show toggle (a i) y = insert (a i) y from if_neg z,
      (Function.Involutive.injective (toggle_twice (a i))).eq_iff]

theorem project_sum (e : Function.Surjective a) (g : Finset W → ℝ) :
    (uniform V).E (fun x => g (project a x)) = weight a ∅ * ∑ y, g y := by
  have t (x : Finset V) : g (project a x) =
      ∑ y, g y * ind (project a x = y) := by simp [ind]
  simp_rw [t]
  rw [mean_sum univ (fun y x => g y * ind (project a x = y)),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [(uniform _).left,mul_comm,← weight_constant e y]
  rfl

theorem uniform_project (e : Function.Surjective a) (g : Finset W → ℝ) :
    (uniform V).E (fun x => g (project a x)) = (uniform W).E g := by
  have h := project_sum e (fun _ => 1)
  rw [(uniform _).const,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have u : weight a ∅ = (Fintype.card (Finset W) : ℝ)⁻¹ :=
    (eq_inv_of_mul_eq_one_left h.symm)
  rw [project_sum e,u,mul_sum]
  rfl

end Shape

#print axioms Shape.project_toggle
#print axioms Shape.weight_constant
#print axioms Shape.uniform_project
end Bounds86
