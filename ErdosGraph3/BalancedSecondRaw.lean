import ErdosGraph3.BalancedSecondPotential

/-!
# A crude but uniform high moment

Every r-set of columns lies in at most t rows. Use this to
control the sum of the r-th powers, with an additive allowance
for small row sizes.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}


lemma choose_sum (a : Free P R C (k+1) t) :
    ∑ i ∈ R, (#(row P C i)).choose t ≤ (#C).choose t*k := by
  let D := C.powersetCard t
  have y : ∑ i ∈ R, (#(row P C i)).choose t =
      ∑ F ∈ D, #(R.filter (fun i => F ⊆ P i)) := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun i F => F ⊆ P i) (s := R) (t := D))
    refine sum_congr rfl (fun i _ => ?_)
    rw [← card_powersetCard]
    congr 1
    ext F
    rw [mem_powersetCard,row,subset_inter_iff,bipartiteAbove,mem_filter,
      show D = C.powersetCard t from rfl,mem_powersetCard]
    tauto
  rw [y]
  refine (sum_le_sum (g := fun _ => k) ?_).trans (by simp [D])
  intro F m
  obtain ⟨p,q⟩ := mem_powersetCard.mp m
  exact Nat.le_of_lt_succ (a F p q)

lemma desc_sum (f : Free P R C (t+1) r) :
    ∑ i ∈ R, (#(row P C i)).descFactorial r ≤ t*(#C)^r := by
  have z := Nat.mul_le_mul_left r.factorial (choose_sum f)
  rw [Finset.mul_sum,← mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose,mul_comm _ t] at z
  simp only [Nat.descFactorial_eq_factorial_mul_choose]
  exact z.trans (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))

lemma crude (n r : ℕ) : n^r ≤ (2*r)^r + 2^r*n.descFactorial r := by
  rcases le_total n (2*r) with p|p
  · exact (Nat.pow_le_pow_left p r).trans (Nat.le_add_right _ _)
  · refine le_trans ?_ (Nat.le_add_left _ _)
    refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n r))
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _

theorem raw_high (f : Free P R C (t+1) r) (h : t ≤ r) :
    ∑ i ∈ R, (#(row P C i))^r ≤ #R*(2*r)^r+2^r*(r*(#C)^r) := by
  have z := sum_le_sum (s := R) (fun i _ => crude #(row P C i) r)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← Finset.mul_sum] at z
  exact z.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((desc_sum f).trans (Nat.mul_le_mul_right _ h))) _)

#print axioms choose_sum
#print axioms desc_sum
#print axioms crude
#print axioms raw_high
end Bounds714.Second
