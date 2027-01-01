import ErdosGraph3.TriangleUniversalWorks

/-!
# Just two exterior graphs suffice

We will use only K₂ for the triangle constraint and the
edgeless graph on as many vertices as the old piece for
the bound on independent sets. Contacts range over the
legal sets for each test.
-/

noncomputable section
namespace Bounds544.Interface
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W U : Type} {G : SimpleGraph V} {H : SimpleGraph W} {C : SimpleGraph U}
  {X A B I : Finset V} {Y P : Finset W} {S T : Finset U} {J : Finset (V ⊕ U)}
  {x y : V} {v w : W} {a b : U} {F : Finset V → Finset W} {N : U → Finset V}
  {k : ℕ}

abbrev twoContacts (A B : Finset V) (i : Bool) := if i then A else B

structure Tests (G : SimpleGraph V) (X : Finset V) (H : SimpleGraph W)
    (Y : Finset W) (F : Finset V → Finset W) : Prop where
  old : Limited G X 2
  sub : ∀ ⦃A⦄, Legal G X A → F A ⊆ Y
  edge : ∀ ⦃A B⦄, Legal G X A → Legal G X B → Disjoint A B →
    Limited (glue H ⊤ (F ∘ twoContacts A B)) (Y.disjSum univ) 2
  empty : ∀ N : V → Finset V, (∀ x ∈ X, Legal G X (N x)) → ∀ k,
    Limited (glue G ⊥ N)ᶜ (X.disjSum X) k →
      Limited (glue H ⊥ (F ∘ N))ᶜ (Y.disjSum X) (k+1)

lemma independent_outer (G : SimpleGraph V) (i : Limited G X 2)
    (l : ∀ u ∈ S, Legal G X (N u)) : Compatible G X ⊥ S N := by
  refine ⟨i,?_,fun _ j => (l _ j).sub,fun _ j => (l _ j).ind,?_⟩
  · intro T _ t
    have : #T ≤ 1 := card_le_one.mpr fun _ a _ b =>
      Classical.byContradiction fun e => t a b e
    omega
  exact fun _ _ _ _ e => e.elim

theorem Universal.tests (h : Universal G X H Y F) : Tests G X H Y F := by
  refine ⟨h.old,h.sub,?_,?_⟩
  · intro A B i j d
    have l (b : Bool) : Legal G X (twoContacts A B b) := by cases b;exact j;exact i
    have e : Compatible G X ⊤ univ (twoContacts A B) := by
      refine ⟨h.old,fun T _ _ => (card_le_univ T).trans (by simp),
        fun x _ => (l x).sub,fun x _ => (l x).ind,?_⟩
      intro a _ b _ z
      cases a <;> cases b
      · exact (z.ne rfl).elim
      · exact d.symm
      · exact d
      exact (z.ne rfl).elim
    exact (h.test ⊤ univ (twoContacts A B) (fun b _ => ⟨(l b).sub,(l b).small⟩)
      e.triangle_free).1
  intro N l
  exact (h.test ⊥ X N (fun x i => ⟨(l _ i).sub,(l _ i).small⟩)
    (independent_outer G h.old l).triangle_free).2

#print axioms independent_outer
#print axioms Universal.tests
end Bounds544.Interface
