import ErdosGraph3.EvenCircuitSeparate

/-!
# Switching parts and restricting direction sets

Cyclically reindexing one side exchanges points with lines.
This makes it possible to replicate either side.
-/

noncomputable section
namespace Bounds572
open Finset SimpleGraph Function
open scoped Classical

variable {P L A B : Type} {R : P → L → Prop} {k m n s t q : ℕ}

lemma Short.dual [NeZero k] (h : Short R k) : Short (fun l x => R x l) k := by
  intro l p u w z
  apply h (p := p) (l := fun i => l (i+1)) _ z (fun i => w (i+1))
  exact fun i => ⟨(u i).2,(u (i+1)).1⟩

variable {D : Type} {f : P → D → A}

lemma Reduced.restrict [NeZero k] (h : Reduced f k) {g : B → D} (u : Injective g) :
    Reduced (fun x i => f x (g i)) k := by
  intro p a e t
  exact h (p := p) (a := g ∘ a) (fun i => u.ne (e i)) (fun i => ⟨(t i).ne,(t i).stay⟩)

theorem dual_packing [AddGroup A] [NeZero k] (w : 2 ≤ k)
    (h : ∀ m : ℕ, [NeZero m] → 2 ≤ m → m ≤ k → Reduced f m) :
    Packing k (D × A) P A := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' w
  exact ⟨fun l x => tint f x l,fun c =>
    flat_range j (fun m _ u b => ((h m u b).short c).dual)⟩

theorem directions [AddGroup A] [NeZero k] (w : 2 ≤ k)
    (h : ∀ m : ℕ, [NeZero m] → 2 ≤ m → m ≤ k → Reduced f m)
    {g : B → D} (u : Injective g) : Packing k P (B × A) A :=
  packing (f := fun x i => f x (g i)) w (fun m _ a b => (h m a b).restrict u)

#print axioms Short.dual
#print axioms Reduced.restrict
#print axioms dual_packing
#print axioms directions
end Bounds572
