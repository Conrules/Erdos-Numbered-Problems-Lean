import ErdosGraph3.PlaneGreedyCosts

/-!
# Counting the missed blocks that an insertion covers

Each uncovered block has at least n minus the number of
saturated blocks available choices. Count the incidences
in the two orders.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T Q : Finset P} {a : P}
  {n k m H : ℕ} {α β x y z u v : ℝ} {f g : ℕ → ℝ}

variable [Fintype L]

variable [Fintype P]

omit [Fintype P] [Fintype L] in
lemma positive (e : a ∈ A i) (S : Finset P) : 0 < hits A (insert a S) i :=
  card_pos.mpr ⟨a,mem_inter.mpr ⟨e,mem_insert_self _ _⟩⟩

omit [Fintype P] in
lemma recovered (A : L → Finset P) (a : P) (S : Finset P) :
    ∑ i ∈ missed A S, (if a ∈ A i then (1:ℝ) else 0) ≤
    holes A S - holes A (insert a S) := by
  rw [hole_formula,hole_formula,← sum_sub_distrib,missed,sum_filter]
  apply sum_le_sum
  intro i _
  by_cases h : hits A S i = 0
  · by_cases v : a ∈ A i
    · have y := positive v S
      simp [h,v,y.ne']
    simp only [if_pos h,if_neg v]
    split <;> norm_num
  have t : hits A (insert a S) i ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero h) (hit_mono (subset_insert _ _) i))
  simp [h,t]

lemma recovered_sum (h : Family A n) (b : 0 < H) (S : Finset P) :
    ((n:ℝ)-(saturated A H S).card)*holes A S ≤
    ∑ a ∈ openSet A H S, (holes A S - holes A (insert a S)) := by
  refine le_trans ?_ (sum_le_sum fun a _ => recovered A a S)
  rw [sum_comm,holes,mul_comm]
  have e : ((missed A S).card:ℝ)*((n:ℝ)-(saturated A H S).card) =
      ∑ _ ∈ missed A S, ((n:ℝ)-(saturated A H S).card) := by
    rw [sum_const,nsmul_eq_mul]
  rw [e]
  apply sum_le_sum
  intro i u
  have g := available (H := H) h (S := S) (i := i) (by rw [(mem_filter.mp u).2]; exact b)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have r : (openSet A H S).filter (fun a => a ∈ A i) = A i ∩ openSet A H S := by
    ext; simp [and_comm]
  rw [r]
  exact sub_le_iff_le_add.mpr (by exact_mod_cast g)
#print axioms positive
#print axioms recovered
#print axioms recovered_sum
end Bounds1159.Greedy
