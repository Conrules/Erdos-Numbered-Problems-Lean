import ErdosGraph3.SplitRamseyConclusion

/-!
# Keeping a reservoir of positive probability

The goal is to stop refinement before the final pair level.
At a terminal level with larger clique targets we will use
an ordered Erdős–Rado argument on a partially labelled pair
graph. Keep the probability of each tail, including atoms.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

def mass (μ : Law V) (S : Finset V) := ∑ x ∈ S, μ x

lemma mass_nonneg (μ : Law V) (S : Finset V) : 0 ≤ mass μ S :=
  sum_nonneg fun x _ => μ.pos x

lemma mass_univ (μ : Law V) : mass μ univ = 1 := μ.total

lemma mass_mono (μ : Law V) (e : S ⊆ T) : mass μ S ≤ mass μ T :=
  sum_le_sum_of_subset_of_nonneg e (fun x _ _ => μ.pos x)

lemma mass_le (μ : Law V) (S : Finset V) : mass μ S ≤ 1 :=
  (mass_mono μ (subset_univ S)).trans_eq (mass_univ μ)

lemma inhabited (h : 0 < mass μ T) : T.Nonempty := by
  by_contra e
  simp [mass,not_nonempty_iff_eq_empty.mp e] at h

def restrict (μ : Law V) (T : Finset V) (v : 0 < mass μ T) : Law V where
  prob x := if x ∈ T then μ x / mass μ T else 0
  pos x := by split; exact div_nonneg (μ.pos x) v.le; exact le_rfl
  total := by
    rw [←sum_filter,filter_mem_eq_inter,univ_inter,←sum_div]
    exact div_self v.ne'

lemma restrict_dom (v : 0 < mass μ T) (l : exp (-r) ≤ mass μ T) :
    Dom r (restrict μ T v) μ := by
  intro x
  simp only [restrict]
  split
  · rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_right _ (μ.pos _)
    exact (inv_anti₀ (exp_pos _) l).trans_eq (by rw [exp_neg,inv_inv])
  exact mul_nonneg (exp_pos _).le (μ.pos _)

lemma restrict_mass [DecidableEq V] (v : 0 < mass μ T) (S : Finset V) :
    mass (restrict μ T v) S * mass μ T = mass μ (S ∩ T) := by
  simp only [mass,restrict,Finset.sum_mul,ite_mul,zero_mul]
  rw [←sum_filter,filter_mem_eq_inter]
  apply sum_congr rfl
  intro x _
  exact div_mul_cancel₀ _ v.ne'

#print axioms restrict_dom
#print axioms restrict_mass
end Bounds562.Early
