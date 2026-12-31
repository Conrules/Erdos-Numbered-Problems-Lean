import ErdosGraph3.CubeHostOverlay

/-!
# A lift with cliques over every loop

Between different fibres keep the seven-edge pattern
for related triples and the complete pattern in the other
related pairs. Over a base loop we use every simple edge.
-/

noncomputable section
namespace Bounds576.Host
open Finset SimpleGraph Bounds567.Cube Bounds766.EdgeCube
open scoped Classical

variable {U : Type*} {S : Finset U} {R : U → U → Prop}
  {sym : ∀ ⦃x y⦄, R x y → R y x}

variable [LinearOrder S]

def filled (S : Finset U) [LinearOrder S] {R : U → U → Prop}
    (sym : ∀ ⦃x y⦄, R x y → R y x) : SimpleGraph (Point S) where
  Adj x y := x ≠ y ∧ R (base x) (base y) ∧ (base x = base y ∨ accepts x y)
  symm := by
    constructor
    rintro x y ⟨n,e,t⟩
    refine ⟨n.symm,sym e,t.imp Eq.symm ?_⟩
    cases x <;> cases y <;> exact id
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem filled_free (S : Finset U) [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x)
    (h : Thin R) : ¬Q3 ⊑ filled S sym :=
  overlay (small S) (fun _ _ _ _ p q r t => h p.2.1 q.2.1 r.2.1 t.2.1) (six_free S sym)
    (fun _ _ p e => ⟨p.1,p.2.1,p.2.2.resolve_left e⟩)

lemma independent (i j : S) : ¬ (filled S sym).Adj (.inr i) (.inr j) := by
  intro h
  exact h.1 (congrArg Sum.inr (Subtype.ext (h.2.2.resolve_right id)))

variable [Fintype U]

omit [LinearOrder S] in
lemma fibre_size (S : Finset U) (i : U) :
    #(part (base (S := S)) i) = 2 + flag S i := by
  rw [part,card_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have e : (∑ j : S, if j.val = i then 1 else 0) = flag S i := by
    by_cases a : i ∈ S
    · have m (j : S) : j.val = i ↔ j = ⟨i,a⟩ := ⟨fun h => Subtype.ext h,fun h => by rw [h]⟩
      simp [m,flag,a]
    have t (j : S) : j.val ≠ i := fun h => a (h ▸ j.property)
    simp [t,flag,a]
  simp only [base,Fintype.sum_bool,sum_add_distrib]
  apply congrArg₂ Nat.add
  · rw [show 2 = 1+1 from rfl]
    apply congrArg₂ Nat.add <;> rw [sum_eq_single i] <;> simp <;> intros <;> grind
  exact e

theorem filled_support (S : Finset U) [LinearOrder S] (sym : ∀ ⦃x y⦄, R x y → R y x) :
    Supported (filled S sym) base S R := ⟨fibre_size S,fun _ _ p => p.2.1⟩

#print axioms filled_free
#print axioms independent
#print axioms fibre_size
#print axioms filled_support
end Bounds576.Host
