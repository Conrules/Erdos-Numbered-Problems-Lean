import ErdosGraph3.ParityManyCones
import ErdosGraph3.ParityColors

/-!
# Several exceptional sets in one lift

The fibre of each label i is independent. A vertex marked as
far from i cannot have a neighbour in that fibre. A signed face
has all possible cross edges. On a side containing a vertex marked
i all vertices must be far from i, and no other label is allowed.

The lift copies just the unmarked vertices. A common tip is joined
to every copy. Each label also gets a tip, joined to its old fibre
and to all copies far from the fibre. All tips are independent.
-/

namespace Bounds1013.Parity
open Bounds1011 SimpleGraph

structure Pattern (I V : Type) where
  G : SimpleGraph V
  mark : V → Option I
  far : I → V → Prop
  member : ∀ ⦃i x⦄, mark x = some i → far i x
  unique : ∀ ⦃i j x⦄, far i x → mark x = some j → i = j
  separate : ∀ ⦃i x y⦄, mark x = some i → G.Adj x y → ¬far i y

namespace Pattern
variable {I V : Type} (L : Pattern I V)

def face (l : Word V) : Prop :=
  (∀ x ∈ l, ∀ y ∈ l, x.1 ≠ y.1 → L.G.Adj x.2 y.2) ∧
  (∀ x ∈ l, ∀ i, L.mark x.2 = some i → ∀ y ∈ l, x.1 = y.1 → L.far i y.2)

theorem down : Down L.face := by
  intro s t h ht
  exact ⟨fun x hx y hy => ht.1 x (h hx) y (h hy),
    fun x hx i he y hy => ht.2 x (h hx) i he y (h hy)⟩

theorem reflect (l : Word V) (hl : L.face l) : L.face (turn l) := by
  constructor
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact hl.1 a ha b hb (fun eq => hne (congrArg Bool.not eq))
  · intro x hx i he y hy eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact hl.2 a ha i he b hb (by simpa [opp] using eq)

theorem needs {k : ℕ} (h : Height L.face (k+1)) : Needs L.G k :=
  h.needs (fun _ hl => hl.1)

abbrev Plain := {x // L.mark x = none}
abbrev Nodes := V ⊕ L.Plain ⊕ Option I
abbrev old (v : V) : L.Nodes := .inl v
abbrev copy (v : L.Plain) : L.Nodes := .inr (.inl v)
abbrev tip (i : Option I) : L.Nodes := .inr (.inr i)

def hits : Option I → V → Prop
  | none, _ => False
  | some i, x => L.mark x = some i

def spans : Option I → V → Prop
  | none, _ => True
  | some i, x => L.far i x

def link : L.Nodes → L.Nodes → Prop
  | .inl i, .inl j => L.G.Adj i j
  | .inl i, .inr (.inl j) => L.G.Adj i j.val
  | .inr (.inl i), .inl j => L.G.Adj i.val j
  | .inl i, .inr (.inr p) => L.hits p i
  | .inr (.inr p), .inl i => L.hits p i
  | .inr (.inl i), .inr (.inr p) => L.spans p i.val
  | .inr (.inr p), .inr (.inl i) => L.spans p i.val
  | _, _ => False

def label : L.Nodes → Option I
  | .inl i => L.mark i
  | _ => none

def remote (i : I) : L.Nodes → Prop
  | .inl v => L.far i v
  | .inr (.inl v) => L.far i v.val
  | .inr (.inr p) => p ≠ some i

def graph : SimpleGraph L.Nodes where
  Adj := L.link
  symm := by
    constructor
    rintro (i|i|p) (j|j|q) h <;> simp only [link] at h ⊢ <;>
      first | exact h | exact h.symm
  loopless := by
    constructor
    rintro (i|i|p) <;> simp [link]

def lift : Pattern I L.Nodes where
  G := L.graph
  mark := L.label
  far := L.remote
  member := by
    rintro i (x|x|p) h <;> simp only [label,remote] at h ⊢
    exact L.member h
    all_goals contradiction
  unique := by
    rintro i j (x|x|p) h e <;> simp only [label,remote] at h e
    exact L.unique h e
    all_goals contradiction
  separate := by
    rintro i (x|x|p) (y|y|q) h e <;> simp only [label,graph,link,remote] at h e ⊢ <;> try contradiction
    · exact L.separate h e
    · exact L.separate h e
    · cases q with
      | none => exact e.elim
      | some j =>
        change L.mark x = some j at e
        exact not_not_intro (e.symm.trans h)

theorem free (h : Tri L.G) : Tri L.lift.G := by
  have ha : ∀ ⦃p i j⦄, L.hits p i → L.hits p j → L.G.Adj i j → False := by
    rintro (_|p) i j hi hj he
    · exact hi.elim
    · exact L.separate hi he (L.member hj)
  have hb : ∀ ⦃p i j⦄, L.hits p i → L.spans p j → L.G.Adj i j → False := by
    rintro (_|p) i j hi hj he
    · exact hi.elim
    · exact L.separate hi he hj
  rintro (i|i|p) (j|j|q) (k|k|r) e f g <;>
    simp only [lift,graph,link] at e f g <;> try contradiction
  all_goals first | exact h _ _ _ e f g | grind [SimpleGraph.Adj.symm]

#print axioms free
end Pattern
end Bounds1013.Parity
