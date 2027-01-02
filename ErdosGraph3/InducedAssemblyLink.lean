import ErdosGraph3.InducedAssemblyLabel
import Mathlib.Data.Finset.Sum

/-!
# Joining two finite graph pieces

All cross edges share the vertex z. We record exact induced degrees
on each side, allowing the sets on either side to be empty.
-/

noncomputable section
namespace Bounds614.Assembly
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

variable {F : SimpleGraph U} {P Q R : Finset U} {a' b' : U}

open Sum (inl inr)

/-- Attach the vertices in R to z, leaving the two graphs otherwise disjoint. -/
def link (F : SimpleGraph U) (G : SimpleGraph V) (R : Finset U) (z : V) :
    SimpleGraph (U ⊕ V) where
  Adj
    | inl a, inl b => F.Adj a b
    | inr a, inr b => G.Adj a b
    | inl a, inr b => a ∈ R ∧ b = z
    | inr b, inl a => a ∈ R ∧ b = z
  symm := ⟨by
    rintro (a|a) (b|b) h
    · exact (show F.Adj a b from h).symm
    · exact h
    · exact h
    · exact (show G.Adj a b from h).symm⟩
  loopless := ⟨by
    rintro (a|a) h
    · exact F.loopless.irrefl _ h
    exact G.loopless.irrefl _ h⟩

theorem left_deg (F : SimpleGraph U) (G : SimpleGraph V) (R : Finset U) (z : V)
    (P : Finset U) (S : Finset V) (a : U) :
    deg (link F G R z) (P.disjSum S) (inl a) =
      deg F P a + if a ∈ R ∧ z ∈ S then 1 else 0 := by
  have h : near (link F G R z) (P.disjSum S) (inl a) =
      (near F P a).disjSum (if a ∈ R ∧ z ∈ S then {z} else ∅) := by
    ext (b|x)
    · simp [mem_near,link]
    by_cases j : x = z
    · subst x
      split_ifs <;> simp [mem_near,link] <;> tauto
    split_ifs <;> simp [mem_near,link,j]
  rw [deg,h,card_disjSum]
  split <;> simp [deg]

theorem right_deg (F : SimpleGraph U) (G : SimpleGraph V) (R : Finset U) (z : V)
    (P : Finset U) (S : Finset V) (x : V) :
    deg (link F G R z) (P.disjSum S) (inr x) =
      (if x = z then #(P ∩ R) else 0) + deg G S x := by
  have h : near (link F G R z) (P.disjSum S) (inr x) =
      (if x = z then P ∩ R else ∅).disjSum (near G S x) := by
    ext (a|y)
    · split_ifs <;> simp_all [mem_near,link]
    simp [mem_near,link]
  rw [deg,h,card_disjSum]
  split <;> simp [deg]

#print axioms left_deg
#print axioms right_deg
end Bounds614.Assembly
