import ErdosGraph3.CubeLayerLoss

/-!
# Peeling directions in a semicomplete relation

For any family of alternatives covering every unordered pair,
some direction has at least half as many outgoing alternatives as
there are other directions. Peeling works independently in each
layer. There need not be any common ordering of the directions.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Layer

variable {V : Type*} {I : Finset V} {R : V → V → Prop}

theorem pivot (c : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → R i j ∨ R j i) (p : I.Nonempty) :
    ∃ i ∈ I, I.card / 2 ≤ (I.filter fun j => j ≠ i ∧ R i j).card := by
  let w (i j : V) : ℕ := if j ≠ i ∧ R i j then 1 else 0
  have a (i : V) (hi : i ∈ I) (j : V) (hj : j ∈ I) :
      1 ≤ w i j + w j i + if i = j then 1 else 0 := by
    by_cases e : i = j
    · simp [e,w]
    rcases c i hi j hj e with h|h
    · simp [w,e,Ne.symm e,h]
    · simp [w,e,Ne.symm e,h]
  have u := sum_le_sum (s := I) fun i hi => sum_le_sum (s := I) fun j hj => a i hi j hj
  have d (i : V) (hi : i ∈ I) : (∑ j ∈ I, if i = j then 1 else 0) = 1 := by
    rw [sum_eq_single_of_mem i hi (fun j _ ne => if_neg (Ne.symm ne)),if_pos rfl]
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at u
  rw [sum_comm (f := fun i j => w j i),sum_congr rfl d,sum_const,smul_eq_mul,mul_one] at u
  obtain ⟨i,hi,h⟩ := exists_max_image I (fun i => ∑ j ∈ I, w i j) p
  have b := sum_le_sum h
  rw [sum_const,smul_eq_mul] at b
  have t : I.card ≤ (∑ j ∈ I, w i j) + (∑ j ∈ I, w i j) + 1 := by
    apply (Nat.le_of_mul_le_mul_left _ (card_pos.mpr p))
    rw [mul_add,mul_add,mul_one]
    omega
  have e : (∑ j ∈ I, w i j) = (I.filter fun j => j ≠ i ∧ R i j).card := by
    simp [w]
  exact ⟨i,hi,by omega⟩

theorem peel {s : ℕ → ℕ} {u : V → ℝ} {v : ℕ → ℝ}
    (c : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → R i j ∨ R j i)
    (small : ∀ r, s r ≤ (r+1)/2)
    (step : ∀ r < I.card, ∀ i ∈ I, ∀ B : Finset V, B.card = s r → i ∉ B →
      (∀ j ∈ B, j ∈ I ∧ R i j) → u i ≤ v r) :
    (∑ i ∈ I, u i) ≤ ∑ r ∈ range I.card, v r := by
  induction I using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with e|h
    · simp [e]
    obtain ⟨i,hi,hi'⟩ := pivot c h
    have t := card_pos.mpr h
    have l := small (J.card - 1)
    rw [Nat.sub_add_cancel t] at l
    obtain ⟨B,b,q⟩ := exists_subset_card_eq (l.trans hi')
    have g := step _ (by omega : J.card-1 < J.card) i hi B q
      (fun u => (mem_filter.mp (b u)).2.1 rfl)
      (fun j hj => ⟨(mem_filter.mp (b hj)).1,(mem_filter.mp (b hj)).2.2⟩)
    have d : (J.erase i).card < J.card := card_lt_card (erase_ssubset hi)
    have a := ih (J.erase i) (erase_ssubset hi)
      (fun x hx y hy => c x (mem_erase.mp hx).2 y (mem_erase.mp hy).2)
      (fun r hr x hx C hc nc z => step r (hr.trans d) x (mem_erase.mp hx).2 C hc nc
        fun j hj => ⟨(mem_erase.mp (z j hj).1).2,(z j hj).2⟩)
    rw [card_erase_of_mem hi] at a
    have k := sum_range_succ v (J.card-1)
    rw [Nat.sub_add_cancel t] at k
    rw [k,← sum_erase_add _ _ hi]
    exact add_le_add a g

end Layer

#print axioms Layer.pivot
#print axioms Layer.peel
end Bounds86
