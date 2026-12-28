import ErdosGraph3.CubeWindowCounts
import ErdosGraph3.CubeTripleBound

/-!
# Arbitrary classes of coordinates in each pair's predictor

The partition may be completely different for each pair. Color
an increasing triple by the three labels obtained when one point
is viewed by the other two. On a homogeneous set each predictor
is automatically invariant under swaps in each of three intervals.
No exterior bits are fixed in this process.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Palette

variable {V C : Type*} [LinearOrder V] {I S : Finset V} {i j a b : V}
  {c : V → V → V → C} {z : C × C × C}

def triple (c : V → V → V → C) (a b d : V) := (c b d a,c a d b,c a b d)

def Reads (I : Finset V) (i j : V) (c : V → C) (p : Finset V → Prop) :=
  ∀ a ∈ I, ∀ b ∈ I, a ≠ i → a ≠ j → b ≠ i → b ≠ j → c a = c b →
    ∀ x : Finset V, a ∉ x → b ∉ x → (p (insert a x) ↔ p (insert b x))

theorem label (m : Triples.Same (triple c) S z)
    (u : i ∈ S) (v : j ∈ S) (lt : i < j) (x : a ∈ S) (y : b ∈ S)
    (s : SameSide i a b) (t : SameSide j a b) : c i j a = c i j b := by
  rcases s with h|h
  · exact congrArg Prod.fst ((m a x i u j v h.1 lt).trans (m b y i u j v h.2 lt).symm)
  rcases t with k|k
  · exact congrArg (fun w => w.2.1) ((m i u a x j v h.1 k.1).trans
      (m i u b y j v h.2 k.2).symm)
  · exact congrArg (fun w => w.2.2) ((m i u j v a x lt k.1).trans
      (m i u j v b y lt k.2).symm)

theorem segments {p : Finset V → Prop} (r : Reads I i j (c i j) p)
    (g : S ⊆ I) (m : Triples.Same (triple c) S z)
    (u : i ∈ S) (v : j ∈ S) (lt : i < j) : Window.Segments S i j p := by
  intro a ha b hb s t
  exact r a (g ha) b (g hb) (s.elim (fun h => h.1.ne) (fun h => h.1.ne'))
    (t.elim (fun h => h.1.ne) (fun h => h.1.ne'))
    (s.elim (fun h => h.2.ne) (fun h => h.2.ne'))
    (t.elim (fun h => h.2.ne) (fun h => h.2.ne')) (label m u v lt ha hb s t)

def bound (N q : ℕ) := Triples.limit (q*(q*q)) (Window.depthLimit N)

theorem bound_pos (N q : ℕ) : 0 < bound N q := Triples.limit_pos _ _

variable [Fintype V] {N : ℕ} {f : Rules V}

def Predict (C : Type*) (N : ℕ) (I : Finset V) (f : Rules V) :=
  ∃ c : V → V → V → C, ∀ i ∈ I, ∀ j ∈ I, i < j →
    ∃ p, Reads I i j (c i j) p ∧ Window.fault f i j p ≤ 1 / (N : ℝ)^2

theorem Predict.supply [Fintype C] [Nonempty C] (a : Predict C N I f) :
    Window.Supply N (bound N (Fintype.card C)) I f := by
  obtain ⟨c,r⟩ := a
  intro J u l
  have v : Triples.limit (Fintype.card (C × C × C)) (Window.depthLimit N) ≤ J.card := by
    simpa only [Fintype.card_prod,bound] using l
  obtain ⟨S,t,w,z,h⟩ := Triples.homogeneous (triple c) v
  have g := t.trans u
  refine ⟨S,t,w,?_⟩
  intro i hi j hj lt
  obtain ⟨p,y,b⟩ := r i (g hi) j (g hj) lt
  exact ⟨p,segments y g h hi hj lt,b⟩

end Palette

#print axioms Palette.label
#print axioms Palette.Predict.supply
end Bounds86
