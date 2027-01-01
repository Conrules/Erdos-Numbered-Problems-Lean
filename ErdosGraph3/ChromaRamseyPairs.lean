import ErdosGraph3.ChromaRamseyBase
import ErdosGraph3.RatioColorPaint

/-!
# A clique from a small high-chromatic subgraph

Pair off nonadjacent vertices and reserve one colour for
each deleted pair. A clique remains when no pair is left.
The argument applies to an arbitrary set of vertices.
-/

noncomputable section
namespace Bounds87
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

variable {U V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B : Finset V} {x y : V} {n k m l r t d b : ℕ} {a c p q ε : ℝ}

open Bounds627

lemma distinct_paint (G : SimpleGraph V) (S : Finset V) : Paint G S #S := by
  let f := Fintype.equivFin S
  refine ⟨fun x => if h : x ∈ S then (f ⟨x,h⟩).val else 0,?_,?_⟩
  · intro x i
    simp only [dif_pos i]
    simpa using (f ⟨x,i⟩).isLt
  intro x i y j h
  simp only [dif_pos i,dif_pos j]
  exact fun e => h.ne (congrArg Subtype.val (f.injective (Fin.ext e)))

lemma pairs (G : SimpleGraph V) (S : Finset V) :
    ∃ c : ℕ, Paint G S c ∧ ∃ T ⊆ S, G.IsClique (T : Set V) ∧ 2*c = #S + #T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : G.IsClique (S : Set V)
    · exact ⟨_,distinct_paint G S,S,le_rfl,h,two_mul _⟩
    obtain ⟨x,y,e,z⟩ := G.not_isClique_iff.mp h
    let B : Finset V := {x.val,y.val}
    have a : B ⊆ S := insert_subset x.property (singleton_subset_iff.mpr y.property)
    have b : Gᶜ.IsClique (B : Set V) := by
      rw [show B = {x.val,y.val} from rfl,coe_insert,coe_singleton,isClique_pair]
      exact fun t => ⟨t,z⟩
    have t := card_sdiff_add_card_eq_card a
    have f : x.val ≠ y.val := fun u => e (Subtype.ext u)
    rw [show #B = 2 from card_pair f] at t
    have q : S \ B ⊂ S := Finset.ssubset_iff_subset_ne.mpr
      ⟨sdiff_subset,fun l => by rw [l] at t;omega⟩
    obtain ⟨c,g,T,j,l,r⟩ := ih _ q
    exact ⟨c+1,fresh g b,T,j.trans sdiff_subset,l,by omega⟩

lemma deficit [Fintype V] (u : ¬ Paint G S k) : 2*(k+1) ≤ #S + G.cliqueNum := by
  obtain ⟨c,g,T,_,h,t⟩ := pairs G S
  have v : k < c := by
    by_contra! l
    obtain ⟨f,i,j⟩ := g
    exact u ⟨f,fun x a => (i x a).trans_le l,j⟩
  have := h.card_le_cliqueNum
  omega

#print axioms distinct_paint
#print axioms pairs
#print axioms deficit
end Bounds87
