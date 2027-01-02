import ErdosGraph3.InducedSubdivisionFormula

/-!
# Two-neighbour domination with a variable cost

A single minimization gives a partial dominating set with a bound
on the number of remaining deficits. It can be applied again at a lower price.
-/

noncomputable section
namespace Bounds614.Window
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps.Trace (near mem_near)
open Bounds544.Shearer (deg deg_add)
open Bounds667 (edges mem_edges edge_subset pair_mem to_pair edge_rep star_card handshake)
open Bounds667.Growth (Floor Sparse)
variable {V U : Type} {G H : SimpleGraph V} {S A B C D E T X Y Z : Finset V}
  {x y z u v : V} {k n m d a b c p q r t l i j : ℕ}

/-- A variable cost for choosing vertices allows several passes
with progressively cheaper repairs. -/
def price (G : SimpleGraph V) (C : Finset V) (b : ℕ) (T : Finset V) :=
  b*#T + ∑ x ∈ C, (2-deg G T x)

lemma price_gain (G : SimpleGraph V) (C : Finset V) (b : ℕ) (i : x ∉ T) :
    price G C b (insert x T) + deg G (lack G C T) x = price G C b T + b := by
  have w := gain G C i
  unfold cost at w
  unfold price
  rw [card_insert_of_notMem i] at w ⊢
  rw [mul_add,mul_one]
  omega

lemma short (d' : Floor G C (d+1)) (u : T ⊆ C)
    (e : ∀ y ∈ C \ T, deg G (lack G C T) y ≤ b) :
    d*#(lack G C T) ≤ b*#C := by
  have g (x) (i : x ∈ lack G C T) : d ≤ deg G (C \ T) x := by
    obtain ⟨a,j⟩ := mem_filter.mp i
    have w := apart G (show Disjoint (C \ T) T from
      Finset.disjoint_left.mpr fun _ i => (mem_sdiff.mp i).2) x
    have z := d' x a
    rw [sdiff_union_of_subset u] at w
    omega
  have w := (sum_le_sum g).trans
    ((transpose G (lack G C T) (C \ T)).le.trans (sum_le_sum e))
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_comm,mul_comm _ b] at w
  exact w.trans (Nat.mul_le_mul_left _ (card_le_card sdiff_subset))

lemma deficit (G : SimpleGraph V) (C T : Finset V) :
    ∑ x ∈ C, (2-deg G T x) ≤ 2*#(lack G C T) := by
  unfold lack
  rw [card_filter,mul_sum]
  refine sum_le_sum fun x _ => ?_
  split <;> omega

theorem improve (f : Floor G C (d+1)) (s : S ⊆ C) (b : ℕ) :
    ∃ T ⊆ C, b*#T ≤ b*#S + 2*#(lack G C S) ∧ d*#(lack G C T) ≤ b*#C := by
  obtain ⟨T,w,t⟩ := exists_min_image C.powerset (price G C b)
    ⟨S,mem_powerset.mpr s⟩
  have u := mem_powerset.mp w
  refine ⟨T,u,?_,short f u ?_⟩
  · have e := t S (mem_powerset.mpr s)
    have := deficit G C S
    unfold price at e
    omega
  intro y h
  obtain ⟨i,j⟩ := mem_sdiff.mp h
  have m := t _ (mem_powerset.mpr (insert_subset i u))
  have := price_gain G C b j
  omega

#print axioms price_gain
#print axioms short
#print axioms deficit
#print axioms improve
end Bounds614.Window
