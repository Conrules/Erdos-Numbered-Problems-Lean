import ErdosGraph3.BalancedBase
import ErdosGraph3.PartiteMaximum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

/-!
# The two extremal-number functions coincide

Map unordered graph edges to two-element sets, keeping their
cardinality and the host order. Both definitions count copies
without any inducedness requirement.
-/

noncomputable section
namespace Bounds714
open Finset SimpleGraph Filter Bounds1158 Bounds567.Packing
open scoped Classical

variable {n r t s k q : ℕ} {H : Finset (Finset (Fin n))}
  {G : SimpleGraph (Fin n)} {ε c x : ℝ}

open Bounds766.Rank

def family (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :=
  G.edgeFinset.image Sym2.toFinset

variable [DecidableRel G.Adj]

lemma family_uniform : Bounds1157.Uniform (family G) 2 := by
  intro e m
  obtain ⟨z,i,rfl⟩ := mem_image.mp m
  induction z using Sym2.ind with
  | _ x y =>
    rw [mem_edgeFinset,mem_edgeSet] at i
    rw [Sym2.toFinset_mk_eq]
    exact card_pair i.ne

lemma family_card : #(family G) = #G.edgeFinset :=
  card_image_of_injective _ pair_injection

lemma graph_family : graph (family G) = G := by
  ext x y
  constructor
  · rintro ⟨_,b⟩
    obtain ⟨z,j,p⟩ := mem_image.mp b
    have h : z = s(x,y) := pair_injection (p.trans Sym2.toFinset_mk_eq.symm)
    rwa [h,mem_edgeFinset,mem_edgeSet] at j
  · intro i
    exact ⟨i.ne,mem_image.mpr ⟨s(x,y),by rwa [mem_edgeFinset,mem_edgeSet],
      Sym2.toFinset_mk_eq⟩⟩

theorem equivalent (n r : ℕ) :
    boxNumber n 2 r = extremalNumber n (completePair r r) := by
  apply le_antisymm
  · refine Finset.sup_le ?_
    intro H m
    obtain ⟨b,h⟩ := mem_filter.mp m
    have i := (Bounds1157.all_uniform n 2).sub (mem_powerset.mp b)
    have w : (completePair r r).Free (graph H) := fun j => h (as_box j)
    have t := card_edgeFinset_le_extremalNumber w
    rw [Fintype.card_fin,← Set.ncard_coe_finset,coe_edgeFinset,realized i] at t
    exact t
  · nth_rw 1 [← Fintype.card_fin n]
    rw [extremalNumber_le_iff]
    intro G _ h
    rw [← family_card]
    refine le_box family_uniform ?_
    intro p
    exact h (by rw [← graph_family (G := G)]; exact as_graph p)

#print axioms family_uniform
#print axioms family_card
#print axioms graph_family
#print axioms equivalent
end Bounds714
