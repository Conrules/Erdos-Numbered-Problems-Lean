import ErdosGraph3.GapLocalBound
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Cast

/-!
# The balanced colouring threshold in Erdős problem 563

Work with ordered edge counts, so that adding a group of
vertices contributes twice its cross-edge count.
-/

noncomputable section
namespace Bounds563
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

def near (G : SimpleGraph V) (x : V) (S : Finset V) := S.filter (G.Adj x)

def arcs (G : SimpleGraph V) (X Y : Finset V) : ℝ := ∑ x ∈ X, (#(near G x Y):ℝ)

def mass (G : SimpleGraph V) (X : Finset V) := arcs G X X

def balanced (G : SimpleGraph V) (m : ℕ) (α : ℝ) :=
  ∀ S : Finset V, m ≤ #S →
    α * (#S:ℝ) * (#S-1) < mass G S ∧ α * (#S:ℝ) * (#S-1) < mass Gᶜ S

def F (n : ℕ) (α : ℝ) :=
  sInf {m | ∃ G : SimpleGraph (Fin n), balanced G m α}

lemma mem_near : y ∈ near G x S ↔ y ∈ S ∧ G.Adj x y := mem_filter

lemma arcs_sum (G : SimpleGraph V) (X Y : Finset V) :
    arcs G X Y = ∑ x ∈ X, ∑ y ∈ Y, if G.Adj x y then (1:ℝ) else 0 := by
  simp only [arcs,near,←sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma symmetric (G : SimpleGraph V) (X Y : Finset V) : arcs G X Y = arcs G Y X := by
  rw [arcs_sum,arcs_sum,sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [adj_comm]

lemma mass_add (G : SimpleGraph V) (h : Disjoint X Y) :
    mass G (X ∪ Y) = mass G X + mass G Y + 2*arcs G Y X := by
  have f (A : Finset V) : arcs G (X ∪ Y) A = arcs G X A + arcs G Y A := sum_union h
  unfold mass
  rw [f,symmetric G X (X ∪ Y),symmetric G Y (X ∪ Y),f,f,symmetric G X Y]
  ring

lemma mass_le (G : SimpleGraph V) (X : Finset V) : mass G X ≤ (#X:ℝ)^2 := by
  rw [sq,←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (card_filter_le _ _)
#print axioms arcs_sum
#print axioms symmetric
#print axioms mass_add
#print axioms mass_le
end Bounds563
