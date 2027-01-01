import ErdosGraph3.RamseyFloorConstant

/-!
# A capped measure of the distance from a caterpillar

The grade records whether a shape has gap zero, one, or at
least two. A trimmed tree can retain the original grade up to
the largest grade possible at the new size. When the grade is
one, removing the extra leaf also allows a trim to grade zero.
-/

noncomputable section
namespace Bounds562.Step.Optimal
open Finset Bounds86 Bounds564.Cube Shape Low
open scoped Classical

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {d a b : ℕ} {z : Bool}

variable {h l f c e : ℕ}

def grade (t : Shape) := min (gap t) 2

def cap (n : ℕ) := if n < 4 then 0 else if n < 6 then 1 else 2

lemma cap_le (n : ℕ) : cap n ≤ 2 := by
  unfold cap
  split_ifs <;> omega

lemma limited (t : Shape) : grade t ≤ cap (mass t) := by
  by_cases x : 0 < gap t
  · have a := four x
    obtain ⟨u,d,b,f⟩ := decompose x
    have e := f.defect
    have y := f.minor.le
    have i : 2 ≤ gap t → 6 ≤ mass t := fun l =>
      (at_least_six b (e ▸ l)).trans y
    unfold grade cap
    split_ifs <;> omega
  unfold grade
  omega

lemma keep_grade (h : 0 < m) (i : m ≤ mass t) :
    ∃ u, Minor u t ∧ mass u = m ∧ grade u = min (grade t) (cap m) := by
  let j := min (grade t) (cap m)
  have v : j ≤ gap t := (min_le_left _ _).trans (min_le_left _ _)
  have k : ∃ u, Minor u t ∧ mass u = m ∧ j ≤ gap u := by
    by_cases y : j = 0
    · obtain ⟨u,a,b⟩ := trim h i
      exact ⟨u,a,b,by omega⟩
    have s : 2*j+2 ≤ m := by
      unfold j cap at *
      split_ifs at * <;> omega
    exact trim_gap s i v
  obtain ⟨u,l,g,r⟩ := k
  refine ⟨u,l,g,?_⟩
  have b := limited u
  rw [g] at b
  have := l.grow
  unfold j grade at *
  omega

lemma lose_grade (a : grade t = 1) (h : 0 < m) (i : m < mass t) :
    ∃ u, Minor u t ∧ mass u = m ∧ grade u = 0 := by
  obtain ⟨v,b,y,o⟩ := caterpillar t
  have q : m ≤ mass v := by
    unfold grade gap at a
    omega
  obtain ⟨u,l,g⟩ := trim h q
  exact ⟨u,l.trans b,g,by simp [grade,no_gap.mpr (l.comb_of y)]⟩

#print axioms limited
#print axioms keep_grade
#print axioms lose_grade
end Bounds562.Step.Optimal
