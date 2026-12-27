import ErdosGraph3.ParityCarrier
import ErdosGraph3.ParityColors

/-!
# Overlapping groups of marked vertices

A zone contains a group of marks together with a set of plain
vertices far from the group. The groups need not be disjoint.
Two groups which contain the endpoints of an edge must be apart.
Two groups which share a mark cannot be apart. The distinguished
zone is the set of all plain vertices.

Besides the cross edges, a face requires just one zone containing
each side, with independent choices for the two sides.
-/

namespace Bounds1013.Parity
open Bounds1011 SimpleGraph

structure Cover (I V : Type) where
  G : SimpleGraph V
  plain : V → Bool
  zone : I → V → Prop
  apart : I → I → Prop
  hub : I
  central : ∀ x, zone hub x ↔ plain x = true
  vacant : ∀ i, apart i hub
  empty : ∀ i, apart hub i
  far : ∀ ⦃i x y⦄, plain x = false → zone i x → G.Adj x y → ¬zone i y
  split : ∀ ⦃i j x y⦄, plain x = false → zone i x → plain y = false → zone j y →
    G.Adj x y → apart i j
  common : ∀ ⦃i j x⦄, plain x = false → zone i x → zone j x → ¬apart i j

namespace Cover
variable {I V : Type} (L : Cover I V)

def face (l : Word V) : Prop :=
  (∀ x ∈ l, ∀ y ∈ l, x.1 ≠ y.1 → L.G.Adj x.2 y.2) ∧
    ∀ b : Bool, ∃ i, ∀ x ∈ l, x.1 = b → L.zone i x.2

theorem down : Down L.face := by
  intro s t h ht
  refine ⟨fun x hx y hy => ht.1 x (h hx) y (h hy),?_⟩
  intro b
  obtain ⟨i,hi⟩ := ht.2 b
  exact ⟨i,fun x hx => hi x (h hx)⟩

theorem reflect (l : Word V) (hl : L.face l) : L.face (turn l) := by
  constructor
  · intro x hx y hy hne
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact hl.1 a ha b hb (fun eq => hne (congrArg Bool.not eq))
  · intro b
    obtain ⟨i,hi⟩ := hl.2 (!b)
    refine ⟨i,?_⟩
    intro x hx he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact hi a ha (by rw [← he]; simp [opp])

theorem needs {k : ℕ} (h : Height L.face (k+1)) : Needs L.G k :=
  h.needs (fun _ hl => hl.1)

abbrev Plain := {x // L.plain x = true}
abbrev Nodes := V ⊕ L.Plain ⊕ I
abbrev old (v : V) : L.Nodes := .inl v
abbrev copy (v : L.Plain) : L.Nodes := .inr (.inl v)
abbrev tip (i : I) : L.Nodes := .inr (.inr i)

def link : L.Nodes → L.Nodes → Prop
  | .inl x, .inl y => L.G.Adj x y
  | .inl x, .inr (.inl y) => L.G.Adj x y.val
  | .inr (.inl x), .inl y => L.G.Adj x.val y
  | .inl x, .inr (.inr j) => L.plain x = false ∧ L.zone j x
  | .inr (.inr i), .inl y => L.plain y = false ∧ L.zone i y
  | .inr (.inl x), .inr (.inr j) => L.zone j x.val
  | .inr (.inr i), .inr (.inl y) => L.zone i y.val
  | _, _ => False

def label : L.Nodes → Bool
  | .inl x => L.plain x
  | _ => true

def region (i : I) : L.Nodes → Prop
  | .inl x => L.zone i x
  | .inr (.inl x) => L.zone i x.val
  | .inr (.inr j) => L.apart j i

def graph : SimpleGraph L.Nodes where
  Adj := L.link
  symm := by
    constructor
    rintro (i|i|p) (j|j|q) h <;> simp only [link] at h ⊢ <;>
      first | exact h | exact h.symm
  loopless := by
    constructor
    rintro (i|i|p) <;> simp [link]

def lift : Cover I L.Nodes where
  G := L.graph
  plain := L.label
  zone := L.region
  apart := L.apart
  hub := L.hub
  central := by
    rintro (x|x|p) <;> simp [label,region,L.central,L.vacant]
    exact x.property
  vacant := L.vacant
  empty := L.empty
  far := by
    rintro i (x|x|p) (y|y|q) h e f <;> simp only [label,graph,link,region] at h e f ⊢ <;>
      try contradiction
    · exact L.far h e f
    · exact L.far h e f
    · exact L.common h f.2 e
  split := by
    rintro i j (x|x|p) (y|y|q) h e f d a <;>
      simp only [label,graph,link,region] at h e f d a <;> try contradiction
    exact L.split h e f d a
  common := by
    rintro i j (x|x|p) h e f <;> simp only [label,region] at h e f <;> try contradiction
    exact L.common h e f

theorem free (h : Tri L.G) : Tri L.lift.G := by
  rintro (i|i|p) (j|j|q) (k|k|r) e f g <;>
    simp only [lift,graph,link] at e f g <;> try contradiction
  all_goals first | exact h _ _ _ e f g | grind [SimpleGraph.Adj.symm,Cover.far]

theorem coloured {k : ℕ} {c : V → Fin k} (h : Proper L.G c) :
    ∃ d : L.Nodes → Fin (k+1), Proper L.lift.G d := by
  let d : L.Nodes → Fin (k+1) := Sum.elim (fun i => (c i).succ)
    (Sum.elim (fun i => (c i.val).succ) (fun _ => 0))
  refine ⟨d,?_⟩
  rintro (i|i|p) (j|j|q) <;> simp [d,lift,graph,link] <;>
    first | exact fun e => h e | exact fun _ => (Fin.succ_ne_zero _).symm |
      exact fun _ _ => (Fin.succ_ne_zero _).symm

#print axioms free
#print axioms coloured
end Cover
end Bounds1013.Parity
