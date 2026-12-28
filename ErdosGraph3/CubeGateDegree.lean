import ErdosGraph3.CubeGateThreshold

/-!
# The threshold selects precisely the low-degree side

The forbidden graph of a direction has one vertex per possible
directional input. The gate degree is the number of constraints
on that input. Across a constraint the degrees add to n. The
threshold accepts every input of degree below n/2 and rejects
every input of degree above n/2.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {i j : V}

def gates (B : Finset V) (i : V) (x : Finset V) :=
  (univ.erase i).filter (fun j => gate B i j x)

theorem reflect_sub {B : Finset V} (u : i ∉ B) (x : Finset V) :
    reflect B i x ⊆ univ.erase i := by
  have v : i ∉ reflect B i x := by simp [reflect,flips,u]
  exact fun j h => mem_erase.mpr ⟨fun e => v (e ▸ h),mem_univ _⟩

theorem gates_even {B : Finset V} (u : i ∉ B) {x : Finset V}
    (a : (x.erase i).card % 2 = 0) :
    (gates B i x).card + (reflect B i x).card + 1 = Fintype.card V := by
  have e : gates B i x = univ.erase i \ reflect B i x := by
    ext j
    simp [gates,gate,a]
  rw [e,card_sdiff_add_card_eq_card (reflect_sub u x),card_erase_add_one (mem_univ _),card_univ]

theorem gates_odd {B : Finset V} (u : i ∉ B) {x : Finset V}
    (a : (x.erase i).card % 2 ≠ 0) :
    (gates B i x).card = (reflect B i x).card := by
  have e : gates B i x = reflect B i x := by
    ext j
    simp only [gates,mem_filter,gate,a,false_iff,not_not]
    exact and_iff_right_of_imp (fun v => reflect_sub u x v)
  rw [e]

namespace Tournament
variable (T : Tournament V)

def deg (i : V) (x : Finset V) : ℝ := (gates (T.out i) i x).card

theorem degree_threshold (i : V) (x : Finset V) :
    (T.optimal i x = 1 → 2*T.deg i x ≤ Fintype.card V) ∧
    (T.optimal i x ≠ 1 → (Fintype.card V : ℝ) ≤ 2*T.deg i x) := by
  have r := reflect_parity (T.target_mod i) i x
  have b : Fintype.card V / 2 ≤ T.target i ∧ T.target i ≤ Fintype.card V / 2 + 1 := by
    have v := middle_spec (Fintype.card V) (T.out i).card
    exact ⟨v.1,v.2.1⟩
  have a :
      (T.optimal i x = 1 → 2*(gates (T.out i) i x).card ≤ Fintype.card V) ∧
      (T.optimal i x ≠ 1 → Fintype.card V ≤ 2*(gates (T.out i) i x).card) := by
    simp only [Ne,optimal_iff,threshold]
    by_cases p : (x.erase i).card % 2 = 0
    · have d := gates_even (T.off i) p
      omega
    · have d := gates_odd (T.off i) p
      omega
  unfold deg
  exact_mod_cast a

theorem degree_sum (i : V) (x : Finset V) : T.deg i x =
    ∑ j ∈ univ.erase i, ind (gate (T.out i) i j x) := by
  simp [deg,gates,ind]

theorem weighted_compare (f : Rules V) (i : V) (x : Finset V) :
    (Fintype.card V : ℝ) * (sign (f i x) - sign (T.optimal i x)) ≤
      2 * T.deg i x * (sign (f i x) - sign (T.optimal i x)) := by
  obtain ⟨r,s⟩ := T.degree_threshold i x
  by_cases a : T.optimal i x = 1
  · have e : sign (T.optimal i x) = 1 := if_pos a
    exact mul_le_mul_of_nonpos_right (r a) (sub_nonpos.mpr (e ▸ sign_le _))
  · have e : sign (T.optimal i x) = -1 := if_neg a
    apply mul_le_mul_of_nonneg_right (s a)
    rw [e,sign]
    split <;> norm_num

end Tournament

#print axioms Tournament.degree_threshold
#print axioms Tournament.weighted_compare
end Bounds86
