import ErdosGraph3.ParityColors
import ErdosGraph3.ParityCones

/-!
# The restricted signed faces for a Droogendijk lift

S is independent, its neighbours are in A, and the other vertices
are in B. We allow complete bipartite lists of either orientation.
No side may contain both a vertex of S and a vertex of A.
-/

namespace Bounds1013.Parity
open Bounds1011 SimpleGraph

inductive Zone | S | A | B
  deriving DecidableEq, Repr
open Zone

structure Frame (V : Type) where
  G : SimpleGraph V
  tag : V → Zone
  touches : ∀ ⦃i j⦄, G.Adj i j → tag i = S → tag j = A

namespace Frame
variable {V : Type} (L : Frame V)

def face (l : Word V) : Prop :=
  (∀ x ∈ l, ∀ y ∈ l, x.1 ≠ y.1 → L.G.Adj x.2 y.2) ∧
  (∀ x ∈ l, L.tag x.2 = S → ∀ y ∈ l, x.1 = y.1 → L.tag y.2 ≠ A)

theorem down : Down L.face := by
  intro t l ht h
  exact ⟨fun x hx y hy => h.1 x (ht hx) y (ht hy),
    fun x hx he y hy => h.2 x (ht hx) he y (ht hy)⟩

theorem reflect (l : Word V) (hl : L.face l) : L.face (turn l) := by
  constructor
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact hl.1 a ha b hb (fun eq => hne (congrArg Bool.not eq))
  · intro x hx he y hy eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact hl.2 a ha he b hb (by simpa [opp] using eq)

theorem needs {k : ℕ} (h : Height L.face (k+1)) : Needs L.G k :=
  h.needs (fun _ hl => hl.1)

abbrev Out := {v // L.tag v ≠ S}
abbrev Nodes := V ⊕ L.Out ⊕ Bool
abbrev old (i : V) : L.Nodes := .inl i
abbrev copy (i : L.Out) : L.Nodes := .inr (.inl i)
abbrev tip (p : Bool) : L.Nodes := .inr (.inr p)

def link : L.Nodes → L.Nodes → Prop
  | .inl i, .inl j => L.G.Adj i j
  | .inl i, .inr (.inl j) => L.G.Adj i j.val
  | .inr (.inl i), .inl j => L.G.Adj i.val j
  | .inl i, .inr (.inr p) => p = true ∧ L.tag i = S
  | .inr (.inr p), .inl i => p = true ∧ L.tag i = S
  | .inr (.inl i), .inr (.inr p) => p = false ∨ L.tag i.val = B
  | .inr (.inr p), .inr (.inl i) => p = false ∨ L.tag i.val = B
  | _, _ => False

def label : L.Nodes → Zone
  | .inl i => L.tag i
  | .inr (.inl i) => L.tag i.val
  | .inr (.inr true) => A
  | .inr (.inr false) => B

def graph : SimpleGraph L.Nodes where
  Adj := L.link
  symm := by
    constructor
    rintro (i|i|p) (j|j|q) h <;> simp only [link] at h ⊢ <;>
      first | exact h | exact h.symm
  loopless := by
    constructor
    rintro (i|i|p) <;> simp [link]

def lift : Frame L.Nodes where
  G := L.graph
  tag := L.label
  touches := by
    rintro (i|i|p) (j|j|q) h t <;> simp only [graph,link,label] at h t ⊢
    · exact L.touches h t
    · exact L.touches h t
    · rw [h.1]
    · exact (i.property t).elim
    · exact (i.property t).elim
    · cases p <;> simp at t
    · cases p <;> simp at t

theorem free (h : Tri L.G) : Tri L.lift.G := by
  have no : ∀ ⦃i j⦄, L.G.Adj i j → L.tag i = S → L.tag j = S ∨ L.tag j = B → False := by
    intro i j e hi hj
    rw [L.touches e hi] at hj
    simp at hj
  rintro (i|i|p) (j|j|q) (k|k|r) e f g <;>
    simp only [lift,graph,link] at e f g <;> try contradiction
  all_goals first | exact h _ _ _ e f g | grind [SimpleGraph.Adj.symm]

#print axioms free
end Frame
end Bounds1013.Parity
