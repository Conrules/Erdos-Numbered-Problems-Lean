import ErdosGraph3.BicliqueLocalCycles

/-!
# Opposite edges avoid both endpoints

The two stars at the endpoints of the fixed edge have exactly
one common edge. Subtract their union before counting orientations.
-/

noncomputable section
namespace Bounds560.Local
open Finset SimpleGraph Real Bounds567.Packing RamseyGaps.Local
open scoped Classical Nat

variable {V : Type} {G F : SimpleGraph V} {P Q : Finset V} {x y i j : V}
  {m n k b d : ℕ} {S T B : Finset (Sym2 V)}

variable [Fintype V]

def outside (G : SimpleGraph V) (x y : V) :=
  G.edgeFinset \ (G.incidenceFinset x ∪ G.incidenceFinset y)

def fours (G : SimpleGraph V) (x y : V) :=
  (outside G x y).filter fun e => ∀ i ∈ e, G.Adj x i ∧ G.Adj y i

lemma forget {p : V × V} (u : p ∈ corners G x y) : s(p.1,p.2) ∈ outside G x y := by
  obtain ⟨a,b,c,d,f⟩ := corner.mp u
  refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr f,?_⟩
  simp only [mem_union,mem_incidenceFinset,mk'_mem_incidenceSet_iff]
  exact fun h => h.elim (fun j => j.2.elim a.symm d.ne) (fun j => j.2.elim c.ne.symm b.symm)

theorem outside_count (h : G.Adj x y) :
    #(outside G x y) + G.degree x + G.degree y = G.edgeSet.ncard + 1 := by
  have l : G.incidenceFinset x ∩ G.incidenceFinset y = {s(x,y)} := by
    apply coe_injective
    rw [coe_inter,coe_incidenceFinset,coe_incidenceFinset,coe_singleton]
    exact G.incidenceSet_inter_incidenceSet_of_adj h
  have e : #G.edgeFinset = G.edgeSet.ncard :=
    G.edgeFinset_card.trans Nat.card_eq_fintype_card.symm
  have j := card_union_add_card_inter (G.incidenceFinset x) (G.incidenceFinset y)
  rw [l,card_singleton,card_incidenceFinset_eq_degree,card_incidenceFinset_eq_degree] at j
  have b : G.incidenceFinset x ∪ G.incidenceFinset y ⊆ G.edgeFinset :=
    union_subset (G.incidenceFinset_subset _) (G.incidenceFinset_subset _)
  have q := card_le_card b
  rw [outside,card_sdiff_of_subset b]
  omega
#print axioms forget
#print axioms outside_count
end Bounds560.Local
