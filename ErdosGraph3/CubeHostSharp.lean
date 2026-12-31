import ErdosGraph3.CubeHostTriangle

/-!
# The minimum-degree hypothesis is best possible

A thin, symmetric relation with two off-diagonal neighbours
per point can violate the host bound. The gap is exactly
one edge in the example on three triples.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

lemma count_two (i : I) : count distinct i = 2 := by
  have a (j : I) : mark distinct i j = if i ≠ j then 1 else 0 := by
    exact indicator distinct i j Iff.rfl
  unfold count
  simp_rw [a]
  fin_cases i <;> decide

lemma triangle_bill : bill distinct univ = 6 := by
  have h : loops distinct = 0 := by simp [loops,mark,distinct]
  have k : selectedLoops distinct univ = 0 := h
  have u : insideSum distinct univ = 6 := by
    unfold insideSum mass
    rw [sum_comm]
    change (∑ x : I, count distinct x) = 6
    simp [count_two,I]
  have t := bill_eq distinct univ
  omega

lemma mirror_distinct : ∀ ⦃i j⦄, distinct i j → distinct j i := fun _ _ h => Ne.symm h

theorem sharp :
    Thin distinct ∧ (∀ i, count distinct i = 2 + mark distinct i i) ∧
    Supported triangle Prod.fst univ distinct ∧ ¬Q3 ⊑ triangle ∧
    4*(∑ i, count distinct i) + 4*(∑ i ∈ (univ : Finset I), count distinct i) <
      2*triangle.edgeSet.ncard + bill distinct univ := by
  refine ⟨triangle_thin,fun i => by simp [count_two,mark,distinct],
    triple_support,triangle_free,?_⟩
  simp [count_two,edges22,triangle_bill,I]

theorem strict [LinearOrder (↑(univ : Finset I))] :
    (filled univ mirror_distinct).edgeSet.ncard + 1 = triangle.edgeSet.ncard := by
  have a := exact_size univ mirror_distinct
  simp only [count_two,triangle_bill,sum_const,card_univ,smul_eq_mul,
    show Fintype.card I = 3 from Fintype.card_fin 3] at a
  rw [edges22]
  omega

#print axioms count_two
#print axioms triangle_bill
#print axioms sharp
#print axioms strict
end Bounds576.Host
