import ErdosGraph3.StarPlaneHub

/-!
# Lower bounds at q²+1 and order q²+q+1

The full construction gives matched lower bounds for
the star Ramsey number and the degree forcing a four-cycle.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

variable {K : Type} [Field K] {n m k q d N : ℕ}

omit [Field K] in
lemma full_size [Fintype K] (e : Fintype.card K = q) :
    Fintype.card (Option (Vertex K)) = q^2+1+q := by
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_prod,e]
  ring

theorem succ_lower (h : IsPrimePow q) : q^2+q+2 ≤ ramsey (q^2+1) := by
  obtain ⟨K,I,J,t⟩ := Bounds572.field_of_size h
  convert ramsey_lower (n := q^2+1) (d := q) (full_size t) (full_thin K)
    (fun x => t ▸ full_degree x) using 1
  ring

theorem full_threshold (h : IsPrimePow q) : q+1 ≤ force4 (q^2+q+1) := by
  obtain ⟨K,I,J,t⟩ := Bounds572.field_of_size h
  apply force4_lower ((full_size t).trans (by ring)) (by omega) (full_thin K)
  intro x
  exact t ▸ full_degree x
#print axioms full_size
#print axioms succ_lower
#print axioms full_threshold
end Bounds552.Plane
