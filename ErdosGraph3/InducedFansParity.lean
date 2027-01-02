import ErdosGraph3.InducedFansPaths

/-!
# Only one parity is possible

A nonempty induced set of minimum degree two includes both
hubs (which can coincide) and a nonempty collection of entire
internal pairs.
-/

noncomputable section
namespace Bounds614.Fans
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

open Sum (inl inr)
variable {P Q : Finset U} {i' : U}

theorem forced (f : Floor (paths U x y) ((P.disjSum Q).disjSum S) 2)
    (a : S ⊆ {x,y}) (u : 3 ≤ #((P.disjSum Q).disjSum S)) :
    P = Q ∧ S = {x,y} := by
  have l : ∀ i ∈ P, i ∈ Q ∧ x ∈ S := by
    intro i p
    have w := f _ (inl_mem_disjSum.mpr (inl_mem_disjSum.mpr p))
    rw [left] at w
    split_ifs at w <;> first | omega | exact ⟨by assumption,by assumption⟩
  have r : ∀ i ∈ Q, i ∈ P ∧ y ∈ S := by
    intro i q
    have w := f _ (inl_mem_disjSum.mpr (inr_mem_disjSum.mpr q))
    rw [right] at w
    split_ifs at w <;> first | omega | exact ⟨by assumption,by assumption⟩
  have e : P = Q := Subset.antisymm (fun i j => (l i j).1) (fun i j => (r i j).1)
  have b : #S ≤ 2 := (card_le_card a).trans (by simpa only [card_singleton] using card_insert_le x ({y} : Finset V))
  rw [card_disjSum,card_disjSum,← e] at u
  obtain ⟨i,j⟩ := card_pos.mp (show 0 < #P by omega)
  exact ⟨e,Subset.antisymm a (insert_subset (l _ j).2 (singleton_subset_iff.mpr
    (r _ (l _ j).1).2))⟩

theorem avoids (P : Finset U) (h : 1 ≤ k) (b : k%2 ≠ #({x,y} : Finset V)%2) :
    Avoids (paths U x y) ((P.disjSum P).disjSum {x,y}) k := by
  intro T i j f
  have t := subset_disjSum.mp i
  have m := toLeft_disjSum_toRight (u:=T)
  have s := toLeft_disjSum_toRight (u:=T.toLeft)
  rw [← s] at m
  rw [← m] at f j
  obtain ⟨e,a⟩ := forced f t.2 (by omega)
  rw [card_disjSum,card_disjSum,e,a] at j
  omega

#print axioms forced
#print axioms avoids
end Bounds614.Fans
