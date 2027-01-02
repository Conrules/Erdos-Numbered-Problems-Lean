import ErdosGraph3.StarPlaneChoice

/-!
# Prescribing the order without losing minimum degree

Keep all points in d columns, retain their poles and then
add any number of the other points. The number of affine
points may be any integer between dq and q².
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

variable {K : Type} [Field K] [Fintype K] {n m k q d N : ℕ} {A : Finset K}

variable {P : Finset (Point K)}

def restrict (T : Finset (Vertex K)) : SimpleGraph T :=
  (graph K).comap Subtype.val

omit [Fintype K] in
theorem thin_restrict (T : Finset (Vertex K)) : Thin (restrict T) := by
  intro x y a b e i j k l
  exact Subtype.ext (thin K (fun t => e (Subtype.ext t)) i j k l)

theorem degree (l : A ×ˢ univ ⊆ P) (z : ↥(P.disjSum A)) :
    #A ≤ (restrict (P.disjSum A)).degree z := by
  let G := restrict (P.disjSum A)
  obtain ⟨g,t,v⟩ := choices l z.property
  let h : A → G.neighborSet z := fun u => ⟨⟨g u,(v u).1⟩,(v u).2⟩
  have b : Function.Injective h := by
    intro u w e
    exact t (congrArg Subtype.val (congrArg Subtype.val e))
  simpa only [Fintype.card_coe,card_neighborSet_eq_degree] using
    Fintype.card_le_of_injective h b

omit [Field K] in
theorem rectangle (a : Fintype.card K = q) (i : d ≤ q) (b : d*q ≤ n) (c : n ≤ q^2) :
    ∃ (A : Finset K) (P : Finset (Point K)), #A = d ∧ #P = n ∧ A ×ˢ univ ⊆ P := by
  obtain ⟨A,_,r⟩ := exists_subset_card_eq (show d ≤ #(univ : Finset K) by simpa [a])
  have l : #(A ×ˢ (univ : Finset K)) ≤ n := by
    rw [card_product,card_univ,r,a]
    exact b
  have u : n ≤ #(univ : Finset (Point K)) := by
    rw [card_univ,Fintype.card_prod,a,← sq]
    exact c
  obtain ⟨P,j,_,t⟩ := exists_subsuperset_card_eq (subset_univ _) l u
  exact ⟨A,P,r,t,j⟩
#print axioms thin_restrict
#print axioms degree
#print axioms rectangle
end Bounds552.Plane
