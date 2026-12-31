import ErdosGraph3.EvenCliquePanels

/-!
# The finite improvement in terms of the number of directions

For each point of the original system there are t copies,
and all pairs among the t copies are made adjacent.
-/

noncomputable section
namespace Bounds572.Clique
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n t q : ℕ}

variable {D : Type} {f : P → D → A}

theorem dual [AddGroup A]
    (h : ∀ m : ℕ, [NeZero m] → 2 ≤ m → m ≤ k → Reduced f m) :
    Panels k (D × A) P A := by
  refine ⟨fun l x => tint f x l,?_⟩
  intro c m _ a b
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' a
  exact flat_range j (fun i _ r s => ((h i r (s.trans b)).short c).dual)

theorem gain [AddGroup A] [Fintype A] [Fintype D] [Fintype P] [NeZero k]
    (h : ∀ m : ℕ, [NeZero m] → 2 ≤ m → m ≤ k → Reduced f m)
    (w : t < k) (b : Fintype.card D * Fintype.card A + Fintype.card P * t ≤ n) :
    Fintype.card P * (Fintype.card D*t + t.choose 2) ≤ ex n k :=
  (dual h).lower w (Fintype.card_prod _ _) (by rwa [Fintype.card_prod])

theorem subfamily [AddGroup A] [Fintype A] [Fintype B] [Fintype P] [NeZero k]
    (h : ∀ m : ℕ, [NeZero m] → 2 ≤ m → m ≤ k → Reduced f m)
    {g : B → D} (u : Injective g) (w : t < k)
    (b : Fintype.card B * Fintype.card A + Fintype.card P * t ≤ n) :
    Fintype.card P * (Fintype.card B*t + t.choose 2) ≤ ex n k :=
  gain (f := fun x i => f x (g i)) (fun m _ r s => (h m r s).restrict u) w b

#print axioms dual
#print axioms gain
#print axioms subfamily
end Bounds572.Clique
