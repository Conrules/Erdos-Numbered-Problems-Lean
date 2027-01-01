import Mathlib.Combinatorics.SimpleGraph.Tutte
import ErdosGraph3.ChromaRamseyBase

/-!
# A palette from a perfect matching

Pair the vertices of an auxiliary graph. If the original
vertices are embedded so that adjacent vertices cannot be
paired, the matching gives a proper colouring with half
as many colours as auxiliary vertices.
-/

noncomputable section
namespace Bounds87.Separator
open Finset SimpleGraph Real
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

variable [Fintype W] {M : H.Subgraph}

lemma size (h : M.IsPerfectMatching) :
    2 * Fintype.card M.coe.edgeSet = Fintype.card W := by
  rw [←edgeFinset_card,←sum_degrees_eq_twice_card_edges]
  have g := Subgraph.isPerfectMatching_iff_forall_degree.mp h
  have t (v : M.verts) : M.coe.degree v = 1 := by
    rw [Subgraph.coe_degree]
    convert g v.val using 1
    congr 1
    exact Subsingleton.elim _ _
  apply Eq.trans (b := ∑ _v : M.verts, (1 : ℕ))
  · apply sum_congr rfl
    intro v _
    convert t v using 1
    congr 1
    exact Subsingleton.elim _ _
  rw [sum_const,smul_eq_mul,mul_one,card_univ]
  have l : M.verts = Set.univ := Set.eq_univ_of_forall h.2
  rw [Fintype.card_eq_nat_card,Nat.card_coe_set_eq,l,Set.ncard_univ,Nat.card_eq_fintype_card]

def colour (h : M.IsPerfectMatching) (x : W) : M.coe.edgeSet :=
  let y := (h.1 (h.2 x)).choose
  ⟨s(⟨x,h.2 x⟩,⟨y,h.2 y⟩),(h.1 (h.2 x)).choose_spec.1⟩

omit [Fintype W] in
set_option backward.isDefEq.respectTransparency.types false in
lemma common (h : M.IsPerfectMatching) {x y : W} (e : x ≠ y)
    (u : colour h x = colour h y) : H.Adj x y := by
  rw [colour,colour,Subtype.mk_eq_mk,Sym2.eq_iff] at u
  rcases u with u|u
  · exact (e (congrArg Subtype.val u.1)).elim
  have l := (h.1 (h.2 x)).choose_spec.1
  have v : (h.1 (h.2 x)).choose = y := congrArg Subtype.val u.2
  rw [v] at l
  exact M.adj_sub l

theorem palette (h : M.IsPerfectMatching) (w : Fintype.card W = 2*k)
    (f : V ↪ W) (g : ∀ ⦃x y⦄, G.Adj x y → ¬ H.Adj (f x) (f y)) :
    G.Colorable k := by
  have u : Fintype.card M.coe.edgeSet = k := by have := size h;omega
  let p := Fintype.equivFinOfCardEq u
  exact ⟨Coloring.mk (fun x => p (colour h (f x))) fun {x y} a e =>
    g a (common h (f.injective.ne a.ne) (p.injective e))⟩

#print axioms size
#print axioms common
#print axioms palette
end Bounds87.Separator
