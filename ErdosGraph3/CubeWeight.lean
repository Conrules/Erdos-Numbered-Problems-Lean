import ErdosGraph3.CubeFormula
import ErdosGraph3.CubeScale

/-!
# Charging a wide conjunction to its small submasks

When more than k−1 bits of a pattern are free, some k-subset of
its support lies on the face. Charge the pattern's probability
to each such subset together with the pivot. The total charge
over the full set of axes is at most one per term because a
mask of size s has only 2^s subsets.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {i : V} {S J : Finset V} {k : ℕ}

def weight (k : ℕ) (i : V) (S J : Finset V) : ℝ :=
  ∑ t ∈ S.powersetCard k, if insert i t ⊆ J then ((2 : ℝ)^S.card)⁻¹ else 0

theorem weight_nn (k : ℕ) (i : V) (S J : Finset V) : 0 ≤ weight k i S J := by
  apply sum_nonneg
  intros
  split <;> positivity

theorem weight_ge (hi : i ∈ J) (h : k ≤ (S ∩ J).card) :
    ((2 : ℝ)^S.card)⁻¹ ≤ weight k i S J := by
  obtain ⟨t,g,e⟩ := exists_subset_card_eq h
  have a := mem_powersetCard.mpr ⟨g.trans inter_subset_left,e⟩
  have b := insert_subset hi (g.trans inter_subset_right)
  exact (if_pos b).symm.trans_le (single_le_sum (s := S.powersetCard k)
    (f := fun t => if insert i t ⊆ J then ((2 : ℝ)^S.card)⁻¹ else 0)
    (fun _ _ => by split <;> positivity) a)

theorem weight_scales (k : ℕ) (h : i ∉ S) : Scales k (weight k i S) := by
  unfold weight
  refine scales_sum (s := S.powersetCard k)
    (w := fun t J => if insert i t ⊆ J then ((2 : ℝ)^S.card)⁻¹ else 0) ?_
  intro t ht
  have r := mem_powersetCard.mp ht
  have c : (insert i t).card = k+1 := by
    rw [card_insert_of_notMem (notMem_mono r.1 h),r.2]
  convert! support_scales c (((2 : ℝ)^S.card)⁻¹) using 1
  funext J
  by_cases p : insert i t ⊆ J <;> simp [p]

variable [Fintype V]

theorem weight_univ (k : ℕ) (i : V) (S : Finset V) :
    weight k i S univ = (S.card.choose k : ℝ) / (2 : ℝ)^S.card := by
  simp [weight,nsmul_eq_mul,div_eq_mul_inv]

theorem weight_le (k : ℕ) (i : V) (S : Finset V) : weight k i S univ ≤ 1 := by
  have h : S.powersetCard k ⊆ S.powerset :=
    fun _ ht => mem_powerset.mpr (mem_powersetCard.mp ht).1
  have t := card_le_card h
  rw [card_powersetCard,card_powerset] at t
  rw [weight_univ,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast t

namespace Formula
variable (T : Formula V)

def load (k : ℕ) (J : Finset V) :=
  ∑ i, ∑ p ∈ T.terms i, weight k i p.1 J

theorem load_scales (k : ℕ) : Scales k (T.load k) := by
  unfold load
  exact scales_sum fun i _ => scales_sum fun p hp => weight_scales k (T.off i p hp)

theorem load_le (k : ℕ) : T.load k univ ≤ T.size := by
  simp only [load,size,Nat.cast_sum]
  refine sum_le_sum ?_
  intro i _
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    (sum_le_sum (s := T.terms i) (fun p _ => weight_le k i p.1))

end Formula

#print axioms weight_scales
#print axioms weight_univ
#print axioms Formula.load_le
end Bounds86
