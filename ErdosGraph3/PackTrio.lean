import ErdosGraph3.PackTransfer
import ErdosGraph3.SizePrune

/-!
# An explicit K₃,₃ range for Erdős 567(ii)

Compare Yi Yu, https://zenodo.org/records/24701886, for the order
m^(1/3) log m in the linear regime. Here we prove a finite criterion
via weighted averaging. The constant is independent of the order.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {N d : ℕ}

abbrev K33 := completePair 3 3

lemma trio_prune (eq : Fintype.card V = N) (size : 2 ≤ N) (h : Restricted G 3 2) :
    ∃ B : Finset V, N ≤ 2 * #B ∧
      ∀ v ∈ B, (N:ℝ)^((1:ℝ)/3) * deg G B v ≤ 4*N := by
  let f (v : V) := (deg G univ v)^3
  have e : 2 * ∑ v, f v ≤ #(univ : Finset V) * (64*N^2) := by
    have m := h.moment univ univ
    rw [card_univ,eq] at m ⊢
    norm_num at m
    unfold f
    have k : 4 ≤ N^2 := by nlinarith
    linarith only [m,Nat.mul_le_mul_left N k]
  let B := univ.filter (fun v => f v ≤ 64*N^2)
  have sz := prune univ f (64*N^2) e
  rw [card_univ,eq] at sz
  refine ⟨B,sz,?_⟩
  intro v hv
  have cap := (Nat.pow_le_pow_left (deg_mono G (subset_univ B) v) 3).trans (mem_filter.mp hv).2
  have c : (deg G B v:ℝ)^3 ≤ 64*(N:ℝ)^2 := by exact_mod_cast cap
  have pow : ((N:ℝ)^((1:ℝ)/3))^3 = N := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  by_contra! bad
  have z := pow_lt_pow_left₀ bad (by positivity) (by decide : 3 ≠ 0)
  rw [mul_pow,mul_pow,pow] at z
  linarith only [z,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α := ℝ) N)]

theorem erdos_567_k33 (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (size : 2 ≤ N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 12 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (hd : 30720*(d:ℝ) ≤ (N:ℝ)^((1:ℝ)/3) * log N) : K33 ⊑ G ∨ H ⊑ Gᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  have res : Restricted G 3 2 := restricted_of_missing le_rfl no
  obtain ⟨B,sz,red⟩ := trio_prune eq size res
  have np : 0 < N := by omega
  have v := size_no_isolates H active
  apply transfer eq np (by positivity) (by omega) edges sz red
    (res.mono (by decide) (by decide)) low hd
  intro r ge hN
  have rp : 0 ≤ r := by linarith
  have e : (N:ℝ)^((1:ℝ)/3) = r^40 := by
    rw [hN,← Real.rpow_natCast_mul rp]
    norm_num
  rw [e]
  exact ⟨le_rfl,pow_le_pow_right₀ (by linarith) (by decide)⟩

#print axioms trio_prune
#print axioms erdos_567_k33
end Bounds567.Packing
