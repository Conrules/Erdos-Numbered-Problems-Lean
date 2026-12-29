import ErdosGraph3.JoinThetaCubic

/-!
# Bipartite joins of an edge with a theta graph with leaves

The two anchors are adjacent. Every other vertex is adjacent
to exactly one anchor. The interior is a length-three theta
with t paths, plus k leaves adjacent to its first endpoint.
When t=2 and k=0 this is a cube with a long diagonal.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {t n k l m s : ℕ}

abbrev Body (t k : ℕ) := Vert t ⊕ Fin k
abbrev Nodes (t k : ℕ) := Bool ⊕ Body t k
abbrev Labels (t k : ℕ) := Unit ⊕ Body t k ⊕ Fin k ⊕ Fin 3 × Fin t

def shade : Body t k → Bool
  | .inl (.inl b) => b
  | .inl (.inr (_,b)) => !b
  | .inr _ => true

def inner (z : Vert t) : Nodes t k := .inr (.inl z)

def label : Labels t k → Sym2 (Nodes t k)
  | .inl _ => s(.inl false,.inl true)
  | .inr (.inl z) => s(.inl (shade z),.inr z)
  | .inr (.inr (.inl i)) => s(inner (.inl false),.inr (.inr i))
  | .inr (.inr (.inr p)) => (tag p).map inner

def cone (t k : ℕ) : SimpleGraph (Nodes t k) := fromEdgeSet (Set.range label)

lemma inner_inj : Function.Injective (inner (t := t) (k := k)) := by
  intro a b h
  simpa [inner] using h

lemma label_inj : Function.Injective (label (t := t) (k := k)) := by
  rintro (_ | u | i | ⟨p,a⟩) (_ | v | j | ⟨q,b⟩)
  all_goals try fin_cases p
  all_goals try fin_cases q
  all_goals simp [label,tag,inner]

lemma label_simple : Disjoint (Set.range (label (t := t) (k := k))) Sym2.diagSet := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨(_ | u | i | ⟨p,a⟩),rfl⟩
  all_goals try simp [label,inner]
  fin_cases p <;> simp [tag,inner]

lemma cone_order (t k : ℕ) : Fintype.card (Nodes t k) = 4+2*t+k := by
  simp [Nodes,Body,Vert]
  omega

theorem cone_edges (t k : ℕ) : (cone t k).edgeSet.ncard = 5*t+2*k+3 := by
  rw [cone,(edgeSet_eq_iff _ _).mpr ⟨rfl,label_simple (t := t) (k := k)⟩,
    Set.ncard_range_of_injective label_inj]
  simp [Labels,Body,Vert]
  omega

#print axioms label_inj
#print axioms cone_order
#print axioms cone_edges
end Bounds766.Join
