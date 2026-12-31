import ErdosGraph3.CrownMotion

/-!
# One edge less than a crown graph

Every proper subgraph of the crown is contained in
every one-edge deletion. In particular a graph with one
edge less can serve as a common witness in the strict
extremal-number comparison.
-/

noncomputable section
namespace Bounds766.Crown
open Finset SimpleGraph Bounds766.Squares
open scoped Classical
open scoped ENat

variable {n k l a d : ℕ} {H J K : SimpleGraph (Fin k)} {A : Finset (Fin k)}
  {x y z u v w i j : Fin k}

lemma lost_edge (p : H ≤ across A) (b : K < H) :
    ∃ x ∈ A, ∃ y ∉ A, H.Adj x y ∧ ¬K.Adj x y := by
  by_contra! all
  apply b.not_ge
  intro x y xy
  rcases p xy with m|m
  · exact all x m.1 y m.2 xy
  exact (all y m.2 x m.1 xy.symm).symm

theorem Near.survives (h : Near H A) (sub : K < H) : Survives K H 1 := by
  obtain ⟨i,hi,j,hj,a,b⟩ := lost_edge h.sub sub
  intro J t d
  rcases t.eq_or_lt with rfl|lt
  · exact IsContained.of_le sub.le
  obtain ⟨u,hu,v,hv,r,s⟩ := lost_edge h.sub lt
  obtain ⟨f,fi,fj,p⟩ := h.motion hi hj a hu hv r
  refine isContained_iff_exists_le_comap.mpr ⟨f,?_⟩
  intro x y xy
  change J.Adj (f x) (f y)
  by_contra w
  have g : H.Adj (f x) (f y) := p (sub.le xy)
  have same := only_one t d g w r s
  rw [← fi,← fj,Sym2.eq_iff] at same
  rcases same with ⟨e,z⟩|⟨e,z⟩
  · rw [f.injective e,f.injective z] at xy
    exact b xy
  rw [f.injective e,f.injective z] at xy
  exact b xy.symm

theorem Near.step (h : Near H A) (kn : k ≤ n) (cost : H.edgeSet.ncard = l+1)
    (lp : 0 < l) :
    minExtremalNumber n k l < (extremalNumber n H : ℕ∞) := by
  obtain ⟨K,t,e⟩ := choose_edges (show l ≤ H.edgeSet.ncard by omega)
  have q : K < H := t.lt_of_ne fun s => by rw [s] at e; omega
  have v := (h.survives q).price kn (by omega)
  exact (by_pattern n e).trans_lt (by
    exact_mod_cast (show extremalNumber n K < extremalNumber n H by omega))

#print axioms lost_edge
#print axioms Near.survives
#print axioms Near.step
end Bounds766.Crown
