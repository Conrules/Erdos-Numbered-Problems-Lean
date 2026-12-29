import ErdosGraph3.SevenCubePattern

/-!
# An obstruction to the punctured cube in a two-fold expansion

Suppose every fibre has at most two points and different base
points have at most one common base neighbour. Each of the
three squares has to collapse across a diagonal. The three
choices are incompatible. Loops are allowed in the base relation.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V W : Type*} {G : SimpleGraph V} {π : V → W}

def AtMostTwo (π : V → W) : Prop :=
  ∀ ⦃x y z : V⦄, π x = π y → π x = π z → ¬Apart x y z

def Collapses (π : V → W) (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b x y⦄, G.Adj a x → G.Adj b x → G.Adj a y → G.Adj b y →
    π a = π b ∨ π x = π y

lemma fst_two : AtMostTwo (Prod.fst : W × Bool → W) := by
  rintro ⟨a,s⟩ ⟨b,t⟩ ⟨c,u⟩ (f : a = b) (g : a = c)
  subst b c
  cases s <;> cases t <;> cases u <;> simp [Apart]

lemma copy_apart (f : corner.Copy G) {i j k : Fin 7} (h : Apart i j k) :
    Apart (f i) (f j) (f k) :=
  ⟨f.injective.ne h.1,f.injective.ne h.2.1,f.injective.ne h.2.2⟩

lemma collapse_copy (h : Collapses π G) (f : corner.Copy G) (a b y : Fin 7)
    (t : corner.Adj a 0 ∧ corner.Adj b 0 ∧ corner.Adj a y ∧ corner.Adj b y) :
    π (f a) = π (f b) ∨ π (f 0) = π (f y) :=
  h (f.toHom.map_rel' t.1) (f.toHom.map_rel' t.2.1) (f.toHom.map_rel' t.2.2.1)
    (f.toHom.map_rel' t.2.2.2)

theorem projected_free (p : AtMostTwo π) (h : Collapses π G) : ¬corner ⊑ G := by
  rintro ⟨f⟩
  have a := collapse_copy h f 1 2 4 (by simp [corner,edge_adj])
  have b := collapse_copy h f 1 3 5 (by simp [corner,edge_adj])
  have c := collapse_copy h f 2 3 6 (by simp [corner,edge_adj])
  have q := copy_apart f (show Apart 1 2 3 by unfold Apart; decide)
  have r := copy_apart f (show Apart 0 4 5 by unfold Apart; decide)
  have s := copy_apart f (show Apart 0 4 6 by unfold Apart; decide)
  have t := copy_apart f (show Apart 0 5 6 by unfold Apart; decide)
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c
  · exact p a b q
  · exact p a b q
  · exact p a (a.trans c) q
  · exact p b c t
  · exact p (b.trans c.symm) b q
  · exact p a c s
  · exact p a b r
  · exact p a b r

#print axioms fst_two
#print axioms projected_free
end Bounds766.Seven
