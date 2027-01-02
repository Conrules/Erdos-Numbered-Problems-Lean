import ErdosGraph3.StarPlaneLower

/-!
# Adding a common neighbour to the poles

Connecting a new vertex to all column poles makes a graph
on q²+q+1 vertices. No affine point sees two poles and this
operation preserves the exclusion of four-cycles.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

variable {K : Type} [Field K] {n m k q d N : ℕ}

def pole : Vertex K → Prop
  | .inl _ => False
  | .inr _ => True

def join : Option (Vertex K) → Option (Vertex K) → Prop
  | none, none => False
  | none, some x => pole x
  | some x, none => pole x
  | some x, some y => (graph K).Adj x y

def full (K : Type) [Field K] : SimpleGraph (Option (Vertex K)) where
  Adj := join
  symm := by
    constructor
    rintro (_|x) (_|y) a
    · exact a
    · exact a
    · exact a
    exact (show (graph K).Adj x y from a).symm
  loopless := by
    constructor
    rintro (_|x) h
    · exact h
    exact (show (graph K).Adj x x from h).ne rfl

lemma fixed {x a : Vertex K} (i : (graph K).Adj x a) (e : pole a) :
    a = .inr (mark x) := by
  cases a with
  | inl _ => exact (show False from e).elim
  | inr u =>
    cases x with
    | inr _ => exact (show False from i.2).elim
    | inl y => exact congrArg Sum.inr (show y.1 = u from i.2).symm

theorem full_thin (K : Type) [Field K] : Thin (full K) := by
  change ∀ ⦃x y a b⦄, x ≠ y → join (K := K) x a → join y a → join x b → join y b → a = b
  rintro (_|x) (_|y) (_|a) (_|b) ne i j k l
  all_goals simp only [join,ne_eq,Option.some.injEq] at *
  all_goals first
    | contradiction
    | rfl
    | exact thin K ne i j k l
    | exact (fixed j i).trans (fixed l k).symm
    | exact (fixed i j).trans (fixed k l).symm
    | exact (ne ((fixed k.symm i).trans (fixed l.symm j).symm)).elim
    | exact (ne ((fixed i.symm k).trans (fixed j.symm l).symm)).elim

theorem full_degree [Fintype K] (v : Option (Vertex K)) :
    Fintype.card K ≤ (full K).degree v := by
  have q : ∃ f : K → Option (Vertex K), Function.Injective f ∧
      ∀ u, (full K).Adj v (f u) := by
    rcases v with _ | (x|y)
    · exact ⟨fun u => some (.inr u),fun i j h => Sum.inr.inj (Option.some.inj h),
        fun _ => True.intro⟩
    · exact ⟨fun u => some (select x u),
        fun i j h => (marked x).injective (Option.some.inj h),adjacent x⟩
    exact ⟨fun u => some (.inl (y,u)),fun i j h =>
      congrArg Prod.snd (Sum.inl.inj (Option.some.inj h)),fun _ => ⟨by simp,rfl⟩⟩
  obtain ⟨f,i,j⟩ := q
  let g : K → (full K).neighborSet v := fun u => ⟨f u,j u⟩
  have e : Function.Injective g := fun a b h => i (congrArg Subtype.val h)
  simpa only [card_neighborSet_eq_degree] using Fintype.card_le_of_injective g e
#print axioms full_thin
#print axioms full_degree
end Bounds552.Plane
