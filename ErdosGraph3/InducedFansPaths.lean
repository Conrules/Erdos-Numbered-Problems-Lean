import ErdosGraph3.InducedBallBounds

/-!
# A parity construction for the complementary edge problem

A matching of internal pairs joined to one or two hubs.
An induced set of minimum degree two must retain the mate
and the appropriate hub of every internal vertex.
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

/-- Take one path x-a-b-y for each label in U. If x=y
this gives a windmill of triangles. If x≠y include the edge xy. -/
def paths (U : Type) (x y : V) : SimpleGraph ((U ⊕ U) ⊕ V) where
  Adj
    | inl (inl a), inl (inr b) => a = b
    | inl (inr b), inl (inl a) => a = b
    | inl (inl _), inr v => v = x
    | inr v, inl (inl _) => v = x
    | inl (inr _), inr v => v = y
    | inr v, inl (inr _) => v = y
    | inr v, inr w => v ≠ w
    | _, _ => False
  symm := ⟨by rintro ((a|a)|u) ((b|b)|v) h <;> first | exact h | exact Ne.symm h⟩
  loopless := ⟨by rintro ((a|a)|u) h <;> first | exact h | exact h rfl⟩

theorem left (x y : V) (P Q : Finset U) (S : Finset V) (a : U) :
    deg (paths U x y) ((P.disjSum Q).disjSum S) (inl (inl a)) =
      (if a ∈ Q then 1 else 0) + if x ∈ S then 1 else 0 := by
  have h : near (paths U x y) ((P.disjSum Q).disjSum S) (inl (inl a)) =
      ((∅ : Finset U).disjSum (if a ∈ Q then {a} else ∅)).disjSum
        (if x ∈ S then {x} else ∅) := by
    ext ((b|b)|u)
    · simp [mem_near,paths]
    · by_cases t : b = a
      · subst b
        split_ifs <;> simp_all [mem_near,paths]
      split_ifs <;> simp [mem_near,paths,t,Ne.symm t]
    by_cases t : u = x
    · subst u
      split_ifs <;> simp_all [mem_near,paths]
    split_ifs <;> simp [mem_near,paths,t]
  rw [deg,h,card_disjSum,card_disjSum]
  split_ifs <;> simp

theorem right (x y : V) (P Q : Finset U) (S : Finset V) (a : U) :
    deg (paths U x y) ((P.disjSum Q).disjSum S) (inl (inr a)) =
      (if a ∈ P then 1 else 0) + if y ∈ S then 1 else 0 := by
  have h : near (paths U x y) ((P.disjSum Q).disjSum S) (inl (inr a)) =
      ((if a ∈ P then ({a} : Finset U) else ∅).disjSum (∅ : Finset U)).disjSum
        (if y ∈ S then {y} else ∅) := by
    ext ((b|b)|u)
    · by_cases t : b = a
      · subst b
        split_ifs <;> simp_all [mem_near,paths]
      split_ifs <;> simp [mem_near,paths,t]
    · simp [mem_near,paths]
    by_cases t : u = y
    · subst u
      split_ifs <;> simp_all [mem_near,paths]
    split_ifs <;> simp [mem_near,paths,t]
  rw [deg,h,card_disjSum,card_disjSum]
  split_ifs <;> simp

#print axioms left
#print axioms right
end Bounds614.Fans
