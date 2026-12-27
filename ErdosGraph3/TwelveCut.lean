import ErdosGraph3.TwelveClasses

/-!
# A lower bound for the total weight in all-vertex assignments

At least eleven groups lie outside a single large class, or
at least ten lie outside a chosen pair of large classes. Counting
from these outside vertices gives a total weight of at least 110s.
We retain both orientations of each edge crossing the chosen cut.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d s e k b : ℕ}

variable {τ : V → I}

theorem tally_cut (hc : Balanced c d) (Y : Finset V)
    (h : ∀ x ∈ Yᶜ, k ≤ 2*(∑ y ∈ Y, weight c τ x y) + ∑ y ∈ Yᶜ, weight c τ x y) :
    #Yᶜ*k ≤ tally c τ := by
  have he (x : V) : 2*(∑ y ∈ Y, weight c τ x y) + (∑ y ∈ Yᶜ, weight c τ x y) =
      (∑ y ∈ Y, weight c τ x y) + ∑ y, weight c τ x y := by
    rw [two_mul,add_assoc,sum_add_sum_compl]
  have ht : ∑ x ∈ Yᶜ, ∑ y ∈ Y, weight c τ x y ≤ ∑ y ∈ Y, ∑ x, weight c τ y x := by
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    rw [show (fun x => weight c τ x y) = (fun x => weight c τ y x)
      by funext x; exact weight_symm hc τ x y]
    exact sum_le_sum_of_subset (subset_univ _)
  have hs := sum_le_sum h
  simp only [he,sum_const,smul_eq_mul,sum_add_distrib] at hs
  exact hs.trans ((Nat.add_le_add_right ht _).trans (sum_add_sum_compl Y _).le)

theorem core_weight [Nonempty V] (hc : Balanced c d) (h : Core c U s e) (ht : Correct U τ) :
    110*s ≤ tally c τ := by
  obtain ⟨i,hi⟩ := big_type hc τ
  by_cases hb : ∃ j, i ≠ j ∧ d < #(group τ j)
  · obtain ⟨j,ne,hj⟩ := hb
    let Y := group τ i ∪ group τ j
    have hT := core_outside h ht {i,j} Y (by simp [Y])
    rw [card_pair ne] at hT
    refine le_trans (by omega : 110*s ≤ #Yᶜ*16) (tally_cut hc Y ?_)
    intro x hx
    have ha : x ∉ group τ i ∪ group τ j := mem_compl.mp hx
    simp only [mem_union,in_group_iff,not_or] at ha
    obtain ⟨y,hy,wy⟩ := large_error hc hi ha.1
    obtain ⟨z,hz,wz⟩ := large_error hc hj ha.2
    have hn : y ≠ z := by
      rintro rfl
      exact ne ((in_group_iff.mp hy).symm.trans (in_group_iff.mp hz))
    have sub : ({y,z} : Finset V) ⊆ Y :=
      insert_subset (mem_union_left _ hy) (singleton_subset_iff.mpr (mem_union_right _ hz))
    have hu := sum_le_sum_of_subset (f := weight c τ x) sub
    rw [sum_pair hn] at hu
    omega
  let Y := group τ i
  have hT := core_outside h ht {i} Y (by simp [Y])
  rw [card_singleton] at hT
  refine le_trans (by omega : 110*s ≤ #Yᶜ*10) (tally_cut hc Y ?_)
  intro x hx
  have ha : τ x ≠ i := fun e => mem_compl.mp hx (in_group_iff.mpr e)
  obtain ⟨y,hy,wy⟩ := large_error hc hi ha
  have small : #(group τ (τ x)) ≤ d := le_of_not_gt fun h' => hb ⟨τ x,ha.symm,h'⟩
  obtain ⟨z,hz⟩ := small_error hc small
  have one (S : Finset V) (v : V) (hv : v ∈ S) :
      weight c τ x v ≤ ∑ y ∈ S, weight c τ x y :=
    single_le_sum (fun _ _ => Nat.zero_le _) hv
  by_cases he : z ∈ Y
  · have := one Y z he
    omega
  have := one Y y hy
  have := one Yᶜ z (mem_compl.mpr he)
  omega

theorem uniform_core [Nonempty V] (hc : Balanced c d) (h : Core c U s e)
    (ht : Correct U τ) (close : ∀ x, Close c U x (τ x) s b) (hk : k+b+2*e ≤ s) :
    31680*s*k^5 ≤ labelled c := by
  have ht' := Nat.mul_le_mul_right (k^5) (core_weight hc h ht)
  exact le_trans (by linarith only [ht']) (weight_bound hc h ht close hk)

#print axioms core_weight
#print axioms uniform_core
end Bounds811.Twelve
