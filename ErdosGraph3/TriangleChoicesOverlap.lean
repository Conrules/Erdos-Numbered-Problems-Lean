import ErdosGraph3.TriangleChoicesSupport

/-!
# Bounded overlap between edge tests

A requested edge survives precisely when all its triangle bits
agree with its prescribed pattern. Each bit belongs to just
three edges, so a test overlaps at most three times its width
in tests, including itself when nonempty.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds159.Weight (Book)

variable [Fintype V]

def desired (G : SimpleGraph V) (E : Finset V) :=
  (support G E).filter fun T => Square.marked T E

lemma overlap (G : SimpleGraph V) (E : Finset V) :
    #((edges G univ).filter fun F => ¬Disjoint (support G E) (support G F)) ≤
      #(support G E) * 3 := by
  have s : (edges G univ).filter (fun F => ¬Disjoint (support G E) (support G F)) ⊆
      (support G E).biUnion (fun T => T.powersetCard 2) := by
    intro F i
    obtain ⟨j,h⟩ := mem_filter.mp i
    obtain ⟨T,a,b⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨T,a,mem_powersetCard.mpr ⟨(mem_support.mp b).2.2,two j⟩⟩
  refine ((card_le_card s).trans card_biUnion_le).trans_eq ?_
  have c (T) (i : T ∈ support G E) : #(T.powersetCard 2) = 3 := by
    rw [card_powersetCard,(mem_support.mp i).1]
    decide
  rw [sum_congr rfl c,sum_const,smul_eq_mul]

theorem tests (p : 1 ≤ d) (h : Book G univ (d+1)) :
    Tests (edges G univ) (support G) (desired G) d (d*3) :=
  ⟨by omega,fun _ _ => filter_subset _ _,fun _ i => width h i,
    fun E i => (overlap G E).trans (Nat.mul_le_mul_right _ (width h i))⟩

def prune (G : SimpleGraph V) (σ : Finset (Finset V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ σ ∩ support G {x,y} = desired G {x,y}
  symm := ⟨fun x y a => ⟨a.1.symm,by rw [pair_comm];exact a.2⟩⟩
  loopless := ⟨fun _ a => a.1.ne rfl⟩
#print axioms overlap
#print axioms tests
end Bounds667.Choices
