import ErdosGraph3.EarlyRamseyForward

/-!
# Avoiding a family of rare obstructions while selecting vertices

Charge each forbidden set by the product of the atom masses
of its unselected vertices. On averaging the next insertion,
only the remaining members of that set can increase its charge.
This works for an arbitrary family of bounded rank.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

variable [DecidableEq V] {𝓑 : Finset (Finset V)}

def wt (μ : Law V) (Z : Finset V) := ∏ x ∈ Z, μ x

def risk (μ : Law V) (𝓑 : Finset (Finset V)) (A : Finset V) :=
  ∑ Z ∈ 𝓑, wt μ (Z \ A)

omit [DecidableEq V] in
lemma wt_nonneg (μ : Law V) (Z : Finset V) : 0 ≤ wt μ Z :=
  prod_nonneg fun x _ => μ.pos x

lemma risk_nonneg (μ : Law V) (𝓑 : Finset (Finset V)) (A : Finset V) :
    0 ≤ risk μ 𝓑 A :=
  sum_nonneg fun _ _ => wt_nonneg _ _

lemma charged (g : Z ∈ 𝓑) (h : Z ⊆ A) : 1 ≤ risk μ 𝓑 A := by
  have a := single_le_sum (s := 𝓑) (f := fun W => wt μ (W \ A))
    (fun _ _ => wt_nonneg _ _) g
  simpa [sdiff_eq_empty_iff_subset.mpr h,wt,risk] using a

lemma increment (μ : Law V) (Z A : Finset V) (x : V) :
    μ x * wt μ (Z \ insert x A) ≤
      μ x * wt μ (Z \ A) + if x ∈ Z \ A then wt μ (Z \ A) else 0 := by
  have e : Z \ insert x A = (Z \ A).erase x := by
    ext
    simp only [mem_erase,mem_sdiff,mem_insert]
    tauto
  rw [e]
  split
  · rename_i h
    have g : μ x * wt μ ((Z \ A).erase x) = wt μ (Z \ A) := mul_prod_erase _ μ.prob h
    rw [g]
    exact le_add_of_nonneg_left (mul_nonneg (μ.pos _) (wt_nonneg _ _))
  rename_i h
  rw [erase_eq_of_notMem h,add_zero]

lemma expected (μ : Law V) (A : Finset V) (h : #Z ≤ a) :
    ∑ x, μ x * wt μ (Z \ insert x A) ≤ (a+1:ℝ) * wt μ (Z \ A) := by
  refine (sum_le_sum (fun x _ => increment μ Z A x)).trans ?_
  rw [sum_add_distrib,←Finset.sum_mul,μ.total,←sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,add_mul,add_comm ((a:ℝ) * _)]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset |>.trans h))
      (wt_nonneg _ _))

theorem pick (μ : Law V) (A : Finset V) (h : ∀ Z ∈ 𝓑, #Z ≤ a) (j : 0 < mass μ B) :
    ∃ x ∈ B, mass μ B * risk μ 𝓑 (insert x A) ≤ (a+1:ℝ) * risk μ 𝓑 A := by
  obtain ⟨x,u,v⟩ := exists_min_image B (fun x => risk μ 𝓑 (insert x A)) (inhabited j)
  refine ⟨x,u,?_⟩
  calc
    _ ≤ ∑ y ∈ B, μ y * risk μ 𝓑 (insert y A) := by
      rw [mass,Finset.sum_mul]
      exact sum_le_sum fun y e => mul_le_mul_of_nonneg_left (v y e) (μ.pos _)
    _ ≤ ∑ y, μ y * risk μ 𝓑 (insert y A) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun y _ _ => mul_nonneg (μ.pos _) (risk_nonneg _ _ _))
    _ ≤ _ := by
      simp only [risk,Finset.mul_sum]
      rw [sum_comm]
      exact sum_le_sum fun Z i => expected μ A (h Z i)

#print axioms charged
#print axioms expected
#print axioms pick
end Bounds562.Early
