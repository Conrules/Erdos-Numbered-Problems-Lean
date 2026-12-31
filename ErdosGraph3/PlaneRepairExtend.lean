import ErdosGraph3.PlaneRepairPick

/-!
# Tracking representatives chosen so far

Each block in the current set may have one uncharged
representative, its own. Representatives may coincide.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {r x y z : ℝ}

def Covers (A : L → Finset P) (U : Finset L) (S : Finset P) (f : L → ℕ) :=
  (∀ j ∈ U, 1 ≤ hits A S j) ∧ ∀ j, hits A S j ≤ f j + if j ∈ U then 1 else 0

lemma one_point (A : L → Finset P) (p : P) (j : L) :
    hits A {p} j = if p ∈ A j then 1 else 0 := by
  by_cases h : p ∈ A j <;> simp [hits,h]

lemma Covers.extend {p : P} {f : L → ℕ} (h : Covers A U S f)
    (e : i ∉ U) (a : p ∈ A i) :
    Covers A (insert i U) (S ∪ {p}) (bump A i p f) := by
  constructor
  · intro j w
    rcases mem_insert.mp w with rfl | u
    · refine le_trans ?_ (hit_mono (S := {p}) subset_union_right _)
      rw [one_point,if_pos a]
    exact (h.1 j u).trans (hit_mono subset_union_left j)
  intro j
  refine (hit_union _ _ _ _).trans ?_
  rw [one_point,bump]
  have t := h.2 j
  by_cases b : i = j
  · subst j
    simpa [e,a] using t
  simp only [b,ne_eq,not_false_eq_true,true_and,mem_insert,Ne.symm b,false_or]
  split <;> omega
#print axioms one_point
#print axioms Covers.extend
end Bounds1159
