import ErdosGraph3.BalancedSharp
import ErdosGraph3.PowerFieldWindows

/-!
# Sharp leading coefficient for the square

Apply the field construction with at most one common
neighbour for every pair and the prime-window argument.
This recovers the classical leading coefficient at all orders.
-/

noncomputable section
namespace Bounds714
open Finset SimpleGraph Filter Bounds1158 Bounds567.Packing
open scoped Classical

variable {n r t s k q : ℕ} {H : Finset (Finset (Fin n))}
  {G : SimpleGraph (Fin n)} {ε c x : ℝ}

open Bounds766 Bounds766.Seven Bounds766.Squares Real
open scoped Topology

lemma no_square (w : PairCap G 1) : (completePair 2 2).Free G := by
  intro z
  have i := CosetGraph.pair_of_copy w z
  have t := i (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inl 1)
  have b : ({Sum.inr 0, Sum.inr 1} : Finset (Fin 2 ⊕ Fin 2)) ⊆
      joint (completePair 2 2) (.inl 0) (.inl 1) := by
    intro a m
    simp only [mem_insert,mem_singleton] at m
    rcases m with rfl|rfl <;> simp [completePair,completeBipartiteGraph]
  have g := (card_le_card b).trans t
  rw [card_pair (by decide)] at g
  omega

set_option maxHeartbeats 600000 in
theorem two_sharp : Sharp 2 := by
  intro c i
  have b : c < √(↑(1 : ℕ):ℝ)/2 := by simpa using i
  filter_upwards [eventually_gt_atTop 0,Powers.hosts (by decide : 0 < 1) b] with n hn h
  obtain ⟨G,w,l⟩ := h
  have y : (n:ℝ)^((2:ℝ)-1/↑(2:ℕ)) = (n:ℝ)*√(n:ℝ) := by
    rw [Nat.cast_ofNat,show (2:ℝ)-1/2 = 1+1/2 by norm_num,
      Real.rpow_add (by positivity : (0:ℝ) < n),Real.rpow_one,Real.sqrt_eq_rpow]
  rw [y,← mul_assoc]
  have d := card_edgeFinset_le_extremalNumber (no_square w)
  rw [Fintype.card_fin,← Set.ncard_coe_finset,coe_edgeFinset] at d
  exact l.trans (Nat.cast_le.mpr d)

theorem limit_two :
    Tendsto (fun n : ℕ => (exPair n 2:ℝ)/(n:ℝ)^((2:ℝ)-1/2)) atTop (𝓝 (1/2)) := by
  simpa only [Nat.cast_ofNat] using two_sharp.limit le_rfl

theorem erdos_714_two :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^((2:ℝ)-1/2) ≤ (exPair n 2:ℝ) := by
  simpa only [Nat.cast_ofNat] using two_sharp.erdos_714

theorem erdos_1158_two_two (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(target 2 2 - ε) ≤ (boxNumber n 2 2:ℝ) :=
  two_sharp.erdos_1158 e

#print axioms two_sharp
#print axioms limit_two
#print axioms erdos_714_two
#print axioms erdos_1158_two_two
end Bounds714
