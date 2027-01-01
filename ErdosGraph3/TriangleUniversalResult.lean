import ErdosGraph3.TriangleUniversalProject

/-!
# An upper bound without a projection hypothesis

If a replacement gains five or more vertices, then either
a single outside edge can cause a triangle, or an independent
exterior of order equal to the old piece can cause the
independence number to increase by at least two.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {C : SimpleGraph U}
  {X A B I : Finset V} {Y P : Finset W} {S T : Finset U} {J : Finset (V ⊕ U)}
  {x y : V} {v w : W} {a b : U} {F : Finset V → Finset W} {N : U → Finset V}
  {k : ℕ}

theorem Tests.rule (h : Tests G X H Y F) : Rule G X H Y F :=
  ⟨h.old,h.fresh,h.sub,fun _ => h.independent,fun _ _ => h.separate,fun _ => h.project⟩

theorem test_iff : Tests G X H Y F ↔ Universal G X H Y F :=
  ⟨fun h => h.rule.universal,fun h => h.tests⟩

theorem universal_iff : Universal G X H Y F ↔ Rule G X H Y F :=
  ⟨fun h => h.tests.rule,fun h => h.universal⟩

theorem Universal.gain (h : Universal G X H Y F) : #Y ≤ #X + 4 :=
  h.tests.rule.gain

theorem obstruction (p : Limited G X 2) (q : ∀ ⦃A⦄, Legal G X A → F A ⊆ Y)
    (b : #X + 4 < #Y) :
    (∃ A B, Legal G X A ∧ Legal G X B ∧ Disjoint A B ∧
      ¬ Limited (glue H ⊤ (F ∘ twoContacts A B)) (Y.disjSum univ) 2) ∨
    ∃ (N : V → Finset V) (k : ℕ), (∀ x ∈ X, Legal G X (N x)) ∧
      Limited (glue G ⊥ N)ᶜ (X.disjSum X) k ∧
      ¬ Limited (glue H ⊥ (F ∘ N))ᶜ (Y.disjSum X) (k+1) := by
  by_contra t
  apply b.not_ge
  apply Universal.gain (G := G) (H := H) (F := F)
  apply test_iff.mp
  refine ⟨p,q,?_,?_⟩
  · intro A B i j d
    by_contra g
    exact t (.inl ⟨A,B,i,j,d,g⟩)
  intro N i k c
  by_contra g
  exact t (.inr ⟨N,k,i,c,g⟩)

#print axioms Tests.rule
#print axioms test_iff
#print axioms universal_iff
#print axioms Universal.gain
#print axioms obstruction
end Bounds544.Interface
