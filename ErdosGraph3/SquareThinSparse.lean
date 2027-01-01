import ErdosGraph3.SquareThinWalk

/-!
# Graphs of girth at least five meet the edge cap

Each nonempty set of at most four vertices has a vertex of
degree at most one in the induced graph. Remove such vertices.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

lemma leaf (h : Thin G) (g : NoTri G) (a : S.Nonempty) (l : #S ≤ 4) :
    ∃ x ∈ S, deg G S x ≤ 1 := by
  by_contra! t
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j,b,_⟩ := take_step (t x i) x
  obtain ⟨z,k,c,e⟩ := take_step (t y j) x
  obtain ⟨w,m,d,f⟩ := take_step (t z k) y
  obtain ⟨u,n,p,v⟩ := take_step (t w m) z
  have r := walk h g i j k m n b c d p e f v
  omega

lemma sparse (h : Thin G) (g : NoTri G) (a : S.Nonempty) (l : #S ≤ 4) :
    #(edges G S) < #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,i,b⟩ := leaf h g a l
    have c := card_erase_add_one i
    have d := remove G i
    rcases (S.erase x).eq_empty_or_nonempty with e|e
    · have t : edges G S ⊆ S.powersetCard 2 := filter_subset _ _
      have w := card_le_card t
      have u : #S = 1 := by rw [e,card_empty] at c;omega
      rw [card_powersetCard,u] at w
      rw [u]
      exact w.trans_lt (by decide)
    have w := ih (S.erase x) (erase_ssubset i) e (by omega)
    omega

theorem local_cap (h : Thin G) (g : NoTri G) : Limit G 4 3 := by
  intro S e
  have t := sparse h g (card_pos.mp (by omega : 0 < #S)) e.le
  omega
#print axioms leaf
#print axioms sparse
#print axioms local_cap
end Bounds667.Square
