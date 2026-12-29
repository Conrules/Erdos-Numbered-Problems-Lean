import ErdosGraph3.FourLayerSeven
import ErdosGraph3.SevenDoubleSize

/-!
# Two fields for the nine-edge minimum

Take primes q and p with 2q < p and pq ≤ n.
One field supplies a K₂,₃-free host, the other one
a host avoiding the punctured cube. Both have at least
q²(2q-1) edges.
-/

noncomputable section
namespace Bounds766.Leading
open Finset SimpleGraph Real Bounds766.Seven Bounds766.FieldGraph
open Filter
open scoped ENat Topology
open scoped Classical

variable {n p q k l : ℕ} {a b c : ℝ}

def count (q : ℕ) := q*q*(2*q-1)

lemma count_bound (v : 2*q^2 ≤ n) (h : 2 ≤ q) : count q ≤ n^2/4 := by
  have l : 2*q^3 ≤ q^4 := by
    rw [pow_succ' q 3]
    exact Nat.mul_le_mul_right _ h
  apply le_trans _ (Nat.div_le_div_right (Nat.pow_le_pow_left v 2))
  have m := Nat.mul_le_mul_left (q*q) (show 2*q-1 ≤ 2*q by omega)
  rw [show (2*q^2)^2 = 4*q^4 by ring, Nat.mul_div_cancel_left _ (by decide)]
  unfold count
  linarith only [m,l]

lemma sparse_count (hp : p.Prime) (hq : 2 ≤ q) (small : 2*q < p) (v : p*q ≤ n) :
    ∃ J : SimpleGraph (Fin n), Sparse J ∧ count q ≤ J.edgeSet.ncard := by
  let _ : Fact p.Prime := ⟨hp⟩
  have t : (2:ZMod p) ≠ 0 := by
    simpa using Layers.label_ne (a := 2) (b := 0) (by omega : 2 < p) (by omega) (by decide)
  obtain ⟨J,b,m⟩ := field_order t (r := q) (n := n)
    (by rw [ZMod.card]; exact small) (by rw [ZMod.card]; exact v)
  rw [ZMod.card] at m
  have s : 2*count q ≤ p*q*(2*q-1) := by
    rw [count,← mul_assoc,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small.le)
  exact ⟨J,b,by omega⟩

lemma corner_count (hq : q.Prime) (v : 2*q^2 ≤ n) :
    count q ≤ extremalNumber n corner := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin q) ≤ Fintype.card (ZMod q) by rw [Fintype.card_fin,ZMod.card])
  have b := corner_rect u (n := n) (by rwa [ZMod.card,← sq])
  rwa [ZMod.card] at b

lemma pair_count (hp : p.Prime) (hq : q.Prime) (small : 2*q < p) (v : p*q ≤ n) :
    (count q:ℕ∞) ≤ minExtremalNumber n 7 9 ∧
    (∀ k l : ℕ, 5 ≤ k → (k-1)^2/4 + 1 < l →
      (count q:ℕ∞) ≤ minExtremalNumber n k l) := by
  have f : 2*q^2 ≤ n := by
    rw [sq,← mul_assoc]
    exact (Nat.mul_le_mul_right _ small.le).trans v
  have u := count_bound f hq.two_le
  have t := sparse_count hp hq.two_le small v
  refine ⟨?_,fun _ _ b c => lower_pattern b c u t⟩
  obtain ⟨J,b,e⟩ := t
  exact fixed_nine_lower u b (Fintype.card_fin _).le e (corner_count hq f)

#print axioms sparse_count
#print axioms corner_count
#print axioms pair_count
end Bounds766.Leading
