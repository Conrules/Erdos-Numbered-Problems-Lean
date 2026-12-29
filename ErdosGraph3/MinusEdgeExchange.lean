import ErdosGraph3.MinusEdgeCharge

/-!
# Exchanging the two diagonals of a square

Only ordered pairs with positive codegree and distinct
endpoints are needed. The exchange terms cancel after
transposing the relation between opposite diagonals.
-/

noncomputable section
namespace Bounds766.Missing
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {a b c x y z : V}

variable [Fintype V] {p q : V × V} {S : Finset V}

def active (G : SimpleGraph V) :=
  ((univ : Finset (V × V))).filter (fun p => p.1 ≠ p.2 ∧ 0 < code G p)

lemma mem_active : p ∈ active G ↔ p.1 ≠ p.2 ∧ 0 < code G p := by
  simp [active]

lemma targets (hp : p ∈ active G) : across G p ⊆ active G := by
  intro q hq
  have v := across_flip (mem_active.mp hp).1 hq
  exact mem_active.mpr ⟨(mem_offDiag.mp hq).2.2,card_pos.mpr ⟨p.1,(mem_offDiag.mp v).1⟩⟩

lemma symmetric (hp : p ∈ active G) (hq : q ∈ active G) :
    q ∈ across G p ↔ p ∈ across G q :=
  ⟨across_flip (mem_active.mp hp).1,across_flip (mem_active.mp hq).1⟩

lemma across_sum (hp : p ∈ active G) (f : V × V → ℕ) :
    (∑ q ∈ across G p, f q) =
      ∑ q ∈ active G, if q ∈ across G p then f q else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (targets hp)]

lemma exchange (G : SimpleGraph V) :
    (∑ p ∈ active G, ∑ q ∈ across G p, charge G q) =
    ∑ p ∈ active G, #(across G p)*charge G p := by
  calc
    _ = ∑ p ∈ active G, ∑ q ∈ active G, if q ∈ across G p then charge G q else 0 :=
      sum_congr rfl (fun _ hp => across_sum hp _)
    _ = ∑ q ∈ active G, ∑ p ∈ active G, if p ∈ across G q then charge G q else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun q hq => sum_congr rfl fun p hp => ?_
      simp only [symmetric hp hq]
    _ = _ := by
      refine sum_congr rfl fun q hq => ?_
      rw [← across_sum hq (fun _ => charge G q),sum_const,smul_eq_mul]

theorem sum_balance (h : Avoid G) :
    7*(∑ p ∈ active G, code G p) ≤ 16*#(active G) + 6*∑ p ∈ active G, direct G p := by
  have a := sum_le_sum (s := active G) fun p hp => balance h (mem_active.mp hp).1
  simp only [sum_add_distrib,← Finset.mul_sum,sum_const,smul_eq_mul,exchange] at a
  linarith only [a]

#print axioms exchange
#print axioms sum_balance
end Bounds766.Missing
