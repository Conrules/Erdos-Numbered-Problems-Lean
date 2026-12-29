import ErdosGraph3.FourLayerPrime
import ErdosGraph3.FourLayerObstruction
import ErdosGraph3.FourLayerEdges
import ErdosGraph3.SevenCosetBand

/-!
# Erdős 766. A lower bound of order three quarters for ten edges

For a prime p = 3 mod 4 with p > 16, the natural order is
4p² and the number of edges is 6p³-2p. Non-bipartite patterns
are handled separately. Sampling without replacement gives
a bound at every smaller order.
-/

noncomputable section
namespace Bounds766.Layers
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open scoped ENat

variable {p n : ℕ}

lemma dense (two : 2 ≤ p) : 6*p^3 ≤ (4*p^2)^2/4 := by
  have h := Nat.mul_le_mul_right (p^3) two
  have e : (4*p^2)^2/4 = 4*p^4 := by
    rw [show (4*p^2)^2 = 4*(4*p^4) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [e]
  linarith only [h,Nat.zero_le (p^3)]

theorem field_lower [Fact p.Prime] (L : Layout (ZMod p)) :
    6*p^3 ≤ (minExtremalNumber (4*p^2) 7 10).toNat + 2*p := by
  obtain ⟨H,e,t⟩ := minimum (4*p^2) (k := 7) (l := 10) (by decide)
  rw [← t,ENat.toNat_natCast]
  rcases lt_or_ge (extremalNumber (4*p^2) H) ((4*p^2)^2/4) with s|s
  · have h := ten_free L (Fintype.card_fin 7) (FieldGraph.bipartite_of_fit s) e.ge
    have j := card_edgeFinset_le_extremalNumber h
    rw [points,ZMod.card,← Set.ncard_coe_finset,coe_edgeFinset] at j
    have v := edges_exact L
    rw [ZMod.card] at v
    omega
  exact ((dense (Fact.out : p.Prime).two_le).trans s).trans (Nat.le_add_right ..)

theorem erdos_766_four (pr : p.Prime) (large : 17 ≤ p) (mod : p % 4 = 3) :
    6*p^3 ≤ (minExtremalNumber (4*p^2) 7 10).toNat + 2*p := by
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨L⟩ := layout_exists large mod
  exact field_lower L

lemma rescale {a b p n : ℝ} (p0 : 0 < p) (n2 : 2 ≤ n) (fit : n ≤ 4*p^2)
    (bound : 6*p^3 ≤ a+2*p)
    (thin : a*n*(n-1) ≤ b*(4*p^2)*(4*p^2-1)) :
    3*n*(n-2) ≤ 8*p*b := by
  have hn : 0 ≤ n := by linarith
  have g : 0 < 4*p^2*(4*p^2-1) := by
    have : 0 < 4*p^2-1 := by linarith
    positivity
  apply le_of_mul_le_mul_right _ g
  have t := mul_le_mul_of_nonneg_left thin (show 0 ≤ 8*p by positivity)
  have s := mul_le_mul_of_nonneg_right bound (show 0 ≤ 8*p*n*(n-1) by
    have : 0 ≤ n-1 := by linarith
    positivity)
  have u : 0 ≤ n*(4*p^2)*(3*(4*p^2)-2-n) :=
    mul_nonneg (by positivity) (by linarith)
  linarith only [s,t,u]

theorem erdos_766_four_thin (pr : p.Prime) (large : 17 ≤ p) (mod : p % 4 = 3)
    (n2 : 2 ≤ n) (fit : n ≤ 4*p^2) :
    3*(n:ℝ)*(n-2) ≤ 8*(p:ℝ)*(minExtremalNumber n 7 10).toNat := by
  have s := CosetGraph.thin_lower n2 fit (k := 7) (s := 10) (by decide)
  push_cast at s
  have t := erdos_766_four pr large mod
  exact rescale (by exact_mod_cast pr.pos) (by exact_mod_cast n2)
    (by exact_mod_cast fit) (by exact_mod_cast t) s

#print axioms field_lower
#print axioms erdos_766_four
#print axioms erdos_766_four_thin
end Bounds766.Layers
