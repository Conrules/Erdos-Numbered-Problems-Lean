import ErdosGraph3.CubeSoftPair

/-!
# Conditional averages seen from one direction

Inside the window J the scores remember just the number of ones
before i and after i, as well as bit i itself. Outside J they
remember everything. Shrinking a window gives the exact increase
of the second moment as a mean squared difference.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Window

variable {V : Type*} [LinearOrder V] [Fintype V] {I J : Finset V} {i : V} {f : Rules V}

def smooth (J : Finset V) (i : V) (g : Finset V → ℝ) :=
  orbitMean (pre J i) (orbitMean (post J i) g)

def score (J : Finset V) (f : Rules V) : Scores V :=
  fun i => smooth J i (lower f i)

def power (J : Finset V) (f : Rules V) (i : V) :=
  (uniform V).E (fun x => score J f i x ^ 2)

theorem left (J : Finset V) (f : Rules V) (i : V) : Fixed (pre J i) (score J f i) :=
  orbit_fixed _ _

theorem right (J : Finset V) (f : Rules V) (i : V) : Fixed (post J i) (score J f i) :=
  orbit_cross (pre_post J i) (orbit_fixed _ _)

theorem inner (J : Finset V) (f : Rules V) (i : V) {g : Finset V → ℝ}
    (u : Fixed (pre J i) g) (v : Fixed (post J i) g) :
    (uniform V).E (fun x => score J f i x * g x) =
    (uniform V).E (fun x => lower f i x * g x) :=
  (orbit_inner _ u).trans (orbit_inner _ v)

theorem gain (b : Blind I f) (hi : i ∈ I) (J : Finset V) :
    Soft.gain (score J f) i = bias f i := by
  rw [Soft.gain,score,smooth,orbit_average,orbit_average,lower_mean b hi]

theorem orbit_ge {g : Finset V → ℝ} {a : ℝ} (t : ∀ x, a ≤ g x) (B x : Finset V) :
    a ≤ orbitMean B g x := by
  have h := sum_le_sum (s := fiber B x) (fun y _ => t y)
  rw [sum_const,nsmul_eq_mul] at h
  exact (le_inv_mul_iff₀ (fiber_pos B x)).mpr h

theorem orbit_zero {g : Finset V → ℝ} (h : ∀ x, i ∈ x → g x = 0)
    {B x : Finset V} (ni : i ∉ B) (u : i ∈ x) : orbitMean B g x = 0 := by
  rw [orbitMean,sum_eq_zero (fun y hy => h y (((mem_fiber.mp hy).outside ni).mp u)),mul_zero]

theorem norm (J : Finset V) (f : Rules V) (i : V) (x : Finset V) :
    |score J f i x| ≤ 1 := by
  have b (x : Finset V) := abs_le.mp (lower_abs f i x)
  exact abs_le.mpr ⟨orbit_ge (fun _ => orbit_ge (fun z => (b z).1) _ _) _ _,
    orbit_le (fun _ => orbit_le (fun z => (b z).2) _ _) _ _⟩

theorem valid (J : Finset V) (f : Rules V) : Soft.Valid J (score J f) where
  bound i _ := norm J f i
  off i _ x u := orbit_zero (fun _ h => orbit_zero
    (fun z hz => show lower f i z = 0 from if_pos hz) (by simp) h) (by simp) u
  swap i _ a ha b hb s x na nb := by
    rcases s with t|t
    · exact left J f i _ _ (Orbit.swap (mem_pre.mpr ⟨ha,t.1⟩) (mem_pre.mpr ⟨hb,t.2⟩) na nb)
    · exact right J f i _ _ (Orbit.swap (mem_post.mpr ⟨ha,t.1⟩) (mem_post.mpr ⟨hb,t.2⟩) na nb)

theorem power_bounds (J : Finset V) (f : Rules V) (i : V) :
    0 ≤ power J f i ∧ power J f i ≤ 1 :=
  ⟨(uniform V).nnE fun _ => sq_nonneg _,(uniform V).le fun x =>
    by simpa only [one_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (norm J f i x) 2⟩

theorem increment (u : J ⊆ I) (f : Rules V) (i : V) :
    (uniform V).E (fun x => (score I f i x - score J f i x)^2) =
    power J f i - power I f i := by
  have t : (uniform V).E (fun x => score J f i x * score I f i x) = power I f i := by
    rw [inner J f i
      (fun x y a => left _ _ _ _ _ (a.mono fun _ z =>
        mem_pre.mpr ⟨u (mem_pre.mp z).1,(mem_pre.mp z).2⟩))
      (fun x y a => right _ _ _ _ _ (a.mono fun _ z =>
        mem_post.mpr ⟨u (mem_post.mp z).1,(mem_post.mp z).2⟩))]
    simpa only [power,sq] using (inner I f i (left I f i) (right I f i)).symm
  have e (a b : ℝ) : (a-b)^2 = a^2 + b^2 - 2 * (b * a) := by ring
  simp only [e,(uniform V).sub,(uniform V).add,(uniform V).left,t]
  unfold power
  ring

end Window

#print axioms Window.gain
#print axioms Window.valid
#print axioms Window.increment
end Bounds86
