import ErdosGraph3.CubeOrbitMean

/-!
# Disjoint block averages commute with invariant tests

For disjoint blocks, averaging within one block preserves constancy
under rearrangements of the other. This gives a product bound using
two different conditional expectations. No independence of rule
values is required.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {B C : Finset V}

theorem orbit_cross (d : Disjoint B C) {f : Finset V → ℝ} (h : Fixed C f) :
    Fixed C (orbitMean B f) := by
  intro x y e
  have step (v : Finset V) (hv : v ∈ fiber B x) :
      ∃ w, Orbit C v w ∧ Orbit B y w := Orbit.commute d (mem_fiber.mp hv) e
  let j (v : Finset V) (hv : v ∈ fiber B x) := Classical.choose (step v hv)
  have r (v : Finset V) (hv : v ∈ fiber B x) :
      Orbit C v (j v hv) ∧ Orbit B y (j v hv) := Classical.choose_spec (step v hv)
  have m (v : Finset V) (hv : v ∈ fiber B x) : j v hv ∈ fiber B y :=
    mem_fiber.mpr (r v hv).2
  have i (v : Finset V) (hv : v ∈ fiber B x) (w : Finset V) (hw : w ∈ fiber B x)
      (a : j v hv = j w hw) : v = w := by
    have t := (r v hv).1
    rw [a] at t
    exact Orbit.unique d ((mem_fiber.mp hv).symm.trans (mem_fiber.mp hw))
      (t.trans (r w hw).1.symm)
  have s (w : Finset V) (hw : w ∈ fiber B y) :
      ∃ v, ∃ hv : v ∈ fiber B x, j v hv = w := by
    obtain ⟨v,t,u⟩ := Orbit.commute d (mem_fiber.mp hw) e.symm
    have p := mem_fiber.mpr u
    exact ⟨v,p,Orbit.unique d ((r v p).2.symm.trans (mem_fiber.mp hw))
      ((r v p).1.symm.trans t.symm)⟩
  have c := card_bij j m i s
  have a : (∑ v ∈ fiber B x, f v) = ∑ w ∈ fiber B y, f w :=
    sum_bij j m i s (fun v hv => h _ _ (r v hv).1)
  rw [orbitMean,orbitMean,c,a]

theorem orbit_product {f g u v : Finset V → ℝ}
    (hn : ∀ x, 0 ≤ g x) (hu : ∀ x, 0 ≤ u x) (hg : Fixed B g) (h : Fixed C u)
    (p : ∀ x, f x ≤ orbitMean B u x) (q : ∀ x, g x ≤ orbitMean C v x) :
    (uniform V).E (fun x => f x * g x) ≤ (uniform V).E (fun x => u x * v x) := by
  have e := (uniform V).mono (fun x => mul_le_mul_of_nonneg_right (p x) (hn x))
  rw [orbit_inner _ hg] at e
  have t := (uniform V).mono (fun x => mul_le_mul_of_nonneg_left (q x) (hu x))
  have y := orbit_inner v h
  simp only [mul_comm _ (u _)] at y
  exact e.trans (t.trans_eq y)

#print axioms orbit_cross
#print axioms orbit_product
end Bounds86
