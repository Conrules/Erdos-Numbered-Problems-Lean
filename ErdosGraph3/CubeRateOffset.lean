import ErdosGraph3.CubeRateSample
import ErdosGraph3.CubeFlips

/-!
# Sampling an arbitrary list of directions

Pull a rule back through a random translation of a parity
map. The direction list need not hit every coordinate.
Averaging over the translation reproduces exactly each
one- and two-direction marginal, including repeats.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rate

open Bounds86.Dense Bounds86.Shape

variable {m n : ℕ} {f : Rules (Fin n)} {g : Rules (Fin m)} {p q s : ℝ}

def pull (f : Rules (Fin n)) (a : Fin m → Fin n) (y : Finset (Fin n)) : Rules (Fin m) :=
  fun i x => f (a i) (flips (project a x) y)

theorem swap_flip (i : Fin n) (u v : Finset (Fin n)) :
    flips (toggle i u) v = toggle i (flips u v) := by
  ext j
  by_cases h : j = i
  · subst j
    by_cases w : i ∈ v <;> simp [flips,w]
  simp only [flips,toggle_other h,mem_union,mem_sdiff]

variable (a : Fin m → Fin n)

theorem pull_blind (b : Blind univ f) (y : Finset (Fin n)) : Blind univ (pull f a y) := by
  intro i _ x
  by_cases t : i ∈ x
  · rw [insert_eq_of_mem t]
  rw [pull,pull,project_insert _ t,swap_flip,b.toggle (mem_univ _)]

theorem average_pull (F : Finset (Fin n) → ℝ) :
    (uniform _).E (fun y => (uniform _).E (fun x => F (flips (project a x) y))) =
      (uniform _).E F := by
  rw [(uniform _).commute (uniform _) (fun y x => F (flips (project a x) y))]
  have u (x) : (uniform _).E (fun y => F (flips (project a x) y)) = (uniform _).E F :=
    mean_equiv (Function.Involutive.toPerm _ (flips_twice _)) F
  simp only [u,(uniform _).const]

theorem edge_pull (f : Rules (Fin n)) (i : Fin m) :
    (uniform _).E (fun y => present (pull f a y) i) = present f (a i) :=
  average_pull a (edge f (a i))

theorem pair_pull (f : Rules (Fin n)) (i j : Fin m) :
    (uniform _).E (fun y => whole (pull f a y) i j) = whole f (a i) (a j) := by
  unfold whole prob
  simp only [both,twin_iff,pull,project_toggle,swap_flip]
  simpa only [both,twin_iff] using average_pull a (fun x => ind (both f (a i) (a j) x))

theorem mass_pull (f : Rules (Fin n)) :
    (uniform _).E (fun y => mass (pull f a y)) = ∑ i, present f (a i) := by
  rw [show (fun y => mass (pull f a y)) = (fun y => ∑ i, present (pull f a y) i) from rfl,
    mean_sum univ (fun i y => present (pull f a y) i)]
  simp only [edge_pull]

theorem area_pull (f : Rules (Fin n)) :
    (uniform _).E (fun y => area (pull f a y)) = ∑ i, ∑ j, whole f (a i) (a j) := by
  unfold area pairs
  rw [mean_sum univ (fun i y => ∑ j, whole (pull f a y) i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [mean_sum univ (fun j y => whole (pull f a y) i j)]
  simp only [pair_pull]

end Rate

#print axioms Rate.pull_blind
#print axioms Rate.edge_pull
#print axioms Rate.pair_pull
#print axioms Rate.mass_pull
#print axioms Rate.area_pull
end Bounds86
