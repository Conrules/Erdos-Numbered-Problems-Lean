import ErdosGraph3.PackCommon
import ErdosGraph3.PackLaw

/-!
# Counting stars over two arbitrary sets

The two sets can overlap. Each choice of s distinct leaves has at most t
centres. We keep the factorials in the estimate when removing collisions.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {s t : ℕ}

lemma Restricted.choose (h : Restricted G s t) (B U : Finset V) :
    ∑ z ∈ B, (deg G U z).choose s ≤ (#U).choose s * t := by
  have e (z : V) : (deg G U z).choose s =
      ∑ A ∈ U.powersetCard s, if A ⊆ near G U z then 1 else (0:ℕ) := by
    have eq : (U.powersetCard s).filter (fun A => A ⊆ near G U z) =
        (near G U z).powersetCard s := by
      ext A
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun r => ⟨r.2,r.1.2⟩,fun r => ⟨⟨r.1.trans near_subset,r.2⟩,r.1⟩⟩
    rw [← sum_filter,eq,sum_const,smul_eq_mul,mul_one,card_powersetCard]
    rfl
  simp_rw [e]
  rw [sum_comm]
  calc
    _ ≤ ∑ _A ∈ U.powersetCard s, t := by
      apply sum_le_sum
      intro A hA
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      apply h _ _ (mem_powersetCard.mp hA).2
      intro u hu z hz
      exact (mem_near.mp ((mem_filter.mp hz).2 hu)).2.symm
    _ = _ := by simp

lemma Restricted.star (h : Restricted G s t) (B U : Finset V) :
    ∑ z ∈ B, (deg G U z).descFactorial s ≤ (#U)^s * t := by
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose]
  rw [← Finset.mul_sum]
  refine (Nat.mul_le_mul_left _ (h.choose B U)).trans ?_
  rw [← mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)

lemma collision (a s : ℕ) :
    a^s ≤ 2^s * a.descFactorial s + (2*(s-1))^s := by
  rcases le_total a (2*(s-1)) with lo | hi
  · exact le_add_left (Nat.pow_le_pow_left lo _)
  have e : a ≤ 2*(a+1-s) := by omega
  have v := Nat.pow_le_pow_left e s
  rw [mul_pow] at v
  exact le_add_right (v.trans (Nat.mul_le_mul_left _ (a.pow_sub_le_descFactorial s)))

theorem Restricted.moment (h : Restricted G s t) (B U : Finset V) :
    ∑ z ∈ B, (deg G U z)^s ≤ 2^s * (#U)^s * t + #B * (2*(s-1))^s := by
  calc
    _ ≤ ∑ z ∈ B, (2^s * (deg G U z).descFactorial s + (2*(s-1))^s) :=
      sum_le_sum fun _ _ => collision ..
    _ ≤ _ := by
      rw [sum_add_distrib, ← Finset.mul_sum,sum_const,smul_eq_mul,mul_assoc (2^s)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (h.star B U)) _

#print axioms Restricted.choose
#print axioms Restricted.moment
end Bounds567.Packing
