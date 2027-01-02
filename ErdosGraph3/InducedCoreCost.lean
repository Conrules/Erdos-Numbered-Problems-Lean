import ErdosGraph3.InducedCoreCounts

/-!
# A deterministic partial total domination bound

Minimize twelve times the number of selected vertices plus
the total number of missing contacts. An unselected vertex
then sees at most twelve vertices still needing a contact.
-/

noncomputable section
namespace Bounds614
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

def lack (G : SimpleGraph V) (C T : Finset V) :=
  C.filter fun x => deg G T x < 2

def cost (G : SimpleGraph V) (C T : Finset V) :=
  12*#T + ∑ x ∈ C, (2-deg G T x)

lemma gain (G : SimpleGraph V) (C : Finset V) (i : y ∉ T) :
    cost G C (insert y T) + deg G (lack G C T) y = cost G C T + 12 := by
  have e : deg G (lack G C T) y = #({x ∈ C | deg G T x < 2 ∧ G.Adj y x}) := by
    apply congrArg Finset.card
    ext x
    simp only [mem_near,lack,mem_filter,and_assoc]
  have d (x : V) : (2-deg G (insert y T) x) +
      (if deg G T x < 2 ∧ G.Adj y x then 1 else 0) = 2-deg G T x := by
    by_cases h : G.Adj y x
    · have u : near G (insert y T) x = insert y (near G T x) := by
        simp [near,filter_insert,h.symm]
      have v : deg G (insert y T) x = deg G T x + 1 := by
        rw [deg,u,card_insert_of_notMem (fun z => i (mem_near.mp z).1)]
      simp only [h,and_true]
      split <;> omega
    have v : near G (insert y T) x = near G T x := by
      simp [near,filter_insert,show ¬G.Adj x y from fun u => h u.symm]
    simp [deg,v,h]
  rw [cost,cost,e,card_filter,add_assoc,←sum_add_distrib,
    sum_congr rfl (fun x _ => d x),card_insert_of_notMem i]
  omega

theorem partial_cover (G : SimpleGraph V) (C : Finset V) :
    ∃ T ⊆ C, 12*#T ≤ 2*#C ∧ ∀ y ∈ C \ T, deg G (lack G C T) y ≤ 12 := by
  obtain ⟨T,w,t⟩ := exists_min_image C.powerset (cost G C)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have u := mem_powerset.mp w
  refine ⟨T,u,?_,?_⟩
  · have e := t ∅ (mem_powerset.mpr (empty_subset _))
    have a : cost G C ∅ = 2*#C := by simp [cost,deg,near,mul_comm]
    rw [a,cost] at e
    omega
  intro y h
  obtain ⟨i,j⟩ := mem_sdiff.mp h
  have m := t _ (mem_powerset.mpr (insert_subset i u))
  have b := gain G C j
  omega

#print axioms gain
#print axioms partial_cover
end Bounds614
