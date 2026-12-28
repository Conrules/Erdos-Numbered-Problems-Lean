import ErdosGraph3.PackHScale
import ErdosGraph3.SizeNeighbour
import ErdosGraph3.SizeCap
import ErdosGraph3.SizePrune

/-!
# An enlarged degeneracy range for the H₅ branch of Erdős 567

Let N be the host order. For each fixed 0 < ε ≤ 1/5, the hypotheses
allow m ≤ N^(1-ε) and d of order N^(2/5) log N. The proof packs the
high-degree core by weighted averaging and extends it by a greedy rule.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} [Fintype V] [Fintype W] {N d : ℕ} {p r : ℝ}

theorem erdos_567_h5_pack (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (order : 6 * Fintype.card W ≤ N)
    (scale : HScale N p r (#H.edgeFinset) d) (low : Degenerate H univ d) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  have np : 0 < N := by exact_mod_cast scale.xp
  have pp := scale.toRange.pp
  by_contra bad
  obtain ⟨no,miss⟩ := not_or.mp bad
  obtain ⟨S,sz,x,_,loadx,red⟩ := first_prune eq np no
  let D := deg G S x
  have dn : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
  have sb : (N:ℝ) ≤ 2*(#S:ℝ) := by exact_mod_cast sz
  have upper (B : Finset V) : (#B:ℝ) ≤ N := by
    exact_mod_cast (card_le_univ B).trans_eq eq
  let A := core H N D
  have small : Degenerate H A d := low.restrict (subset_univ _)
  have space : 8*(#A:ℝ)*r ≤ D := scale.space dn (Nat.cast_nonneg _)
    (by exact_mod_cast core_volume H N D)
  apply miss
  apply core_extend sz order red
  by_cases first : p*(D:ℝ) ≤ N
  · obtain ⟨k,hk,cap,vol⟩ := cap_of_missing np sz order red miss
    have budget := scale.first_pairs dn (k := k) (by exact_mod_cast hk)
      (by exact_mod_cast vol) first
    have sn : (0:ℝ) < #S := by linarith [scale.xp]
    have dl : (0:ℝ) < (N:ℝ)/p := div_pos scale.xp pp
    have sup (v : V) (hv : v ∈ S) : (deg G S v:ℝ) ≤ (N:ℝ)/p := by
      refine (Nat.cast_le.mpr (red v hv)).trans ?_
      rw [le_div_iff₀ pp,mul_comm]
      exact first
    apply pack_pairs scale.toRange rfl sn (upper S) dl sup _ scale.spread
      (Nat.cast_nonneg k) _ _ _ small
    · rw [mul_div_cancel₀ _ pp.ne']
      linarith
    · linarith
    · intro v _ z _ ne
      exact Nat.cast_le.mpr (red_pair no cap hk v z ne.symm)
    · have ds : (D:ℝ) ≤ #S := Nat.cast_le.mpr (card_le_card near_subset)
      linarith
  have high : (N:ℝ) ≤ p*D := le_of_not_ge first
  have dp : (0:ℝ) < D := pos_of_mul_pos_right (scale.xp.trans_le high) pp.le
  obtain ⟨B,sub,b,L,c,g⟩ := second_prune eq loadx (near G S x)
    (fun _ hy => (mem_near.mp hy).2) (show #(near G S x) = D from rfl)
    (by exact_mod_cast dp)
  have hB : (D:ℝ) ≤ 2*(#B:ℝ) := by exact_mod_cast b
  have bn : (0:ℝ) < #B := by linarith
  have lim := scale.second_degree dp high (L := L) (by exact_mod_cast c)
  have sup (v : V) (hv : v ∈ B) : (deg G B v : ℝ) ≤ 4*D/p := by
    refine (Nat.cast_le.mpr (g v hv)).trans ?_
    rw [le_div_iff₀ pp,mul_comm]
    exact lim
  apply Fits.mono (B := B) _ (sub.trans near_subset)
  apply pack_pairs scale.toRange rfl bn (upper B) (by positivity) sup _ scale.spread
    (k := 1) zero_le_one _ _ _ small
  · rw [mul_div_cancel₀ _ pp.ne']
    linarith
  · linarith only [hB,scale.second_pairs high]
  · intro v hv z hz ne
    exact_mod_cast red_pair_inside no (p := x) (S := B)
      (fun _ hu => (mem_near.mp (sub hu)).2) v hv z hz ne
  · linarith

#print axioms erdos_567_h5_pack
end Bounds567.Packing
