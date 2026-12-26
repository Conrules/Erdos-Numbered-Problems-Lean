import ErdosGraph3.FourGrowth
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős 811, the eleven-edge family in the graph formulation

We write out the two predicates from the problem formulation, using
Mathlib's TopEdgeLabeling and injectivity of the pullback on edges.
This file needs only Mathlib and the preceding proofs.
-/

noncomputable section
namespace Bounds811
open Finset SimpleGraph Filter
open scoped Classical
variable {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph X} {B : Finset X}

variable {m : ℕ} [NeZero m]

def asFunction (L : TopEdgeLabeling V (Fin m)) (x y : V) : Fin m :=
  if h : x ≠ y then L.get x y h else 0

omit [Fintype V] in
theorem asFunction_get (L : TopEdgeLabeling V (Fin m)) {x y : V} (h : x ≠ y) :
    asFunction L x y = L.get x y h := dif_pos h

theorem of_edge_labeling {L : TopEdgeLabeling V (Fin m)} {d : ℕ}
    (h : ∀ i v, ((L.labelGraph i).neighborSet v).ncard = d) :
    Balanced (asFunction L) d := by
  constructor
  · intro x y
    by_cases ne : x = y
    · rw [ne]
    · rw [asFunction_get L ne,asFunction_get L (Ne.symm ne)]
      exact (EdgeLabeling.get_comm x y _).symm
  · intro v i
    rw [← h i v,Set.ncard_eq_toFinset_card']
    apply congrArg Finset.card
    ext z
    simp only [mem_filter,Set.mem_toFinset,mem_neighborSet,TopEdgeLabeling.labelGraph_adj]
    constructor
    · rintro ⟨_,hz,e⟩
      exact ⟨hz,(asFunction_get L hz).symm.trans e⟩
    · rintro ⟨hz,e⟩
      exact ⟨mem_univ _,hz,(asFunction_get L hz).trans e⟩

omit [Fintype V] in
theorem graph_copy {L : TopEdgeLabeling V (Fin m)} {g : X → V}
    (ok : Placed G (asFunction L) univ g) :
    ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) := by
  have inj : Function.Injective g := fun _ _ eq => ok.inj (mem_univ _) (mem_univ _) eq
  let f : G.Copy (⊤ : SimpleGraph V) :=
    ⟨⟨g,fun e => inj.ne e.ne⟩,inj⟩
  refine ⟨f,?_⟩
  rintro ⟨e,he⟩ ⟨z,hz⟩
  induction e using Sym2.inductionOn with
  | _ i j =>
    induction z using Sym2.inductionOn with
    | _ k l =>
      intro eq
      have ij : G.Adj i j := he
      have kl : G.Adj k l := hz
      apply Subtype.ext
      exact ok.rainbow i (mem_univ _) j (mem_univ _) ij k (mem_univ _) l (mem_univ _) kl
        (by rw [asFunction_get L (inj.ne ij.ne),asFunction_get L (inj.ne kl.ne)]; exact eq)

theorem extension_of_core [Nonempty V] (sz : #B = 4) (build : Grows G B univ)
    (edges : G.edgeSet.ncard ≤ m) {L : TopEdgeLabeling V (Fin m)} {d : ℕ}
    (h : ∀ i v, ((L.labelGraph i).neighborSet v).ncard = d) (large : Fintype.card X ≤ d)
    (core : HasFour (asFunction L)) :
    ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) := by
  have hc := of_edge_labeling h
  obtain ⟨_,p⟩ := build.embed (four_start hc core G sz) hc (by simpa using edges) large
  exact graph_copy p

theorem labelled_extension [Nonempty V] (sz : #B = 4) (build : Grows G B univ)
    (edges : G.edgeSet.ncard ≤ 11) {L : TopEdgeLabeling V Four.C} {d : ℕ}
    (h : ∀ i v, ((L.labelGraph i).neighborSet v).ncard = d) (large : Fintype.card X ≤ d) :
    ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) := by
  obtain ⟨_,p⟩ := grows_from_four (of_edge_labeling h) sz build edges large
  exact graph_copy p

/-- This is the balanced rainbow property from problem 811 for graphs
built from four vertices using leaf additions and isolated vertices,
with exactly eleven edges. The initial four need not form a clique. -/
theorem erdos811_eleven (sz : #B = 4) (build : Grows G B univ)
    (edges : G.edgeSet.ncard = 11) :
    ∀ᶠ n : ℕ in atTop, n ≡ 1 [MOD G.edgeSet.ncard] →
      ∀ L : TopEdgeLabeling (Fin n) (Fin G.edgeSet.ncard),
        (∀ i v, ((L.labelGraph i).neighborSet v).ncard = (n-1)/G.edgeSet.ncard) →
        ∃ f : G.Copy ⊤, Function.Injective (EdgeLabeling.pullback L f.toHom) := by
  rw [edges]
  filter_upwards [eventually_ge_atTop (11*Fintype.card X+1)] with n hn
  intro _ L h
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact labelled_extension sz build edges.le h (by omega)

#print axioms erdos811_eleven
end Bounds811
