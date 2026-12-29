import ErdosGraph3.CubeRateSharp
import ErdosGraph3.CubeCycle

/-!
# Deleting one designated edge from each filled square

For every full square, mark the edge at the lower word in
the smaller direction. Removing all marked edges gives a
square-free rule. Each marked edge costs at most two rooted
incidences, with repetitions only helping.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Critical

open Bounds86.Dense Bounds86.Shape

variable {m n : ℕ} {f : Rules (Fin n)} {g : Rules (Fin m)} {p q s : ℝ}

open Bounds86.Rate
variable {i j : Fin n} {x : Finset (Fin n)} {H : Graph n}

def marked (f : Rules (Fin n)) (i : Fin n) (x : Finset (Fin n)) := ∃ j, full f i j x

def clear (f : Rules (Fin n)) : Rules (Fin n) :=
  fun i x => if marked f i (x.erase i) then 0 else f i x

theorem clear_blind (b : Blind univ f) : Blind univ (clear f) := by
  intro i hi x
  have u : (insert i x).erase i = x.erase i := by ext; simp
  rw [clear,clear,u,b i hi]

theorem clear_one : clear f i x = 1 ↔ ¬ marked f i (x.erase i) ∧ f i x = 1 := by
  by_cases e : marked f i (x.erase i) <;> simp [clear,e]

theorem clear_free (f : Rules (Fin n)) : SquareFree univ (clear f) := by
  intro i _ j _ l x a c u v w z
  obtain ⟨h,k⟩ := clear_one.mp u
  rw [erase_eq_of_notMem a] at h
  exact h ⟨j,l,a,c,k,(clear_one.mp v).2,(clear_one.mp w).2,(clear_one.mp z).2⟩

theorem lost_edge (f : Rules (Fin n)) (i : Fin n) (x : Finset (Fin n)) :
    edge f i x ≤ edge (clear f) i x + ind (marked f i (x.erase i)) := by
  by_cases e : marked f i (x.erase i)
  · rw [show ind (marked f i (x.erase i)) = 1 by simp [ind,e]]
    exact (ind_le _).trans (le_add_of_nonneg_left (ind_nn _))
  by_cases z : f i x = 1 <;> simp [edge,clear,ind,e,z]

theorem marked_count (f : Rules (Fin n)) (i : Fin n) :
    (uniform _).E (fun x => ind (marked f i x)) ≤ ∑ j, sqRate f i j := by
  unfold sqRate
  rw [← mean_sum _ (fun j x => ind (full f i j x))]
  apply (uniform _).mono
  intro x
  have t (j : Fin n) (_ : j ∈ univ) := ind_nn (full f i j x)
  by_cases u : marked f i x
  · obtain ⟨j,v⟩ := u
    exact (ind_le _).trans (by simpa only [ind,if_pos v] using single_le_sum t (mem_univ j))
  rw [ind,if_neg u]
  exact sum_nonneg t

theorem clear_cost (f : Rules (Fin n)) (i : Fin n) :
    present f i ≤ present (clear f) i + 2 * ∑ j, sqRate f i j := by
  have a := (uniform _).mono (lost_edge f i)
  rw [(uniform _).add] at a
  exact a.trans (add_le_add le_rfl ((mean_erase i (marked f i)).trans
    (mul_le_mul_of_nonneg_left (marked_count _ _) (by norm_num))))

theorem removal (b : Blind univ f) : 4 * (mass f - mass (clear f)) ≤ off f := by
  have t := sum_le_sum (s := univ) fun i _ => clear_cost f i
  rw [sum_add_distrib,← mul_sum] at t
  rw [off,area_eq b]
  unfold pairs mass
  linarith only [t]

end Critical

#print axioms Critical.clear_blind
#print axioms Critical.clear_free
#print axioms Critical.removal
end Bounds86
