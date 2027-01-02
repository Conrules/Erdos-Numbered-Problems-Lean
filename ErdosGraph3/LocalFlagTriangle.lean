import ErdosGraph3.LocalFlagBoard
import Mathlib.Data.Matrix.Mul

/-!
# A triangular independence argument for flags

A vector distinguishing a column from all later columns
isolates the first nonzero coefficient in any relation.
The resulting injection bounds the number of columns.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open scoped Matrix

variable {F : Type} [Field F] {d n m L q : ℕ}

variable {ι : Type} [LinearOrder ι] [Fintype ι]

def Separate (b : ι → Fin d → F) :=
  ∀ i, ∃ v, v ⬝ᵥ b i ≠ 0 ∧ ∀ j, i < j → v ⬝ᵥ b j = 0

theorem separate {a b : ι → Fin d → F}
    (t : ∀ i j, i ≤ j → a i ⬝ᵥ b j = 1)
    (s : ∀ i j, i < j → a j ⬝ᵥ b i ≠ 1) : Separate b := by
  intro i
  let T := univ.filter (i < ·)
  rcases T.eq_empty_or_nonempty with e|e
  · refine ⟨a i,by rw [t i i le_rfl]; exact one_ne_zero,fun j h => ?_⟩
    have u : j ∈ T := mem_filter.mpr ⟨mem_univ _,h⟩
    rw [e] at u
    exact (notMem_empty _ u).elim
  let j := T.min' e
  have h := (mem_filter.mp (T.min'_mem e)).2
  refine ⟨a j - a i,?_,?_⟩
  · rw [sub_dotProduct,t i i le_rfl]
    exact sub_ne_zero.mpr (s i j h)
  intro k l
  have w : j ≤ k := T.min'_le _ (mem_filter.mpr ⟨mem_univ _,l⟩)
  rw [sub_dotProduct,t j k w,t i k l.le,sub_self]

def blend (b : ι → Fin d → F) (x : ι → F) := ∑ i, x i • b i

theorem kernel_zero {b : ι → Fin d → F} (t : Separate b)
    {x : ι → F} (u : blend b x = 0) : x = 0 := by
  by_contra z
  let T := univ.filter (fun i => x i ≠ 0)
  obtain ⟨l,g⟩ := Function.ne_iff.mp z
  have w : T.Nonempty := ⟨l,mem_filter.mpr ⟨mem_univ _,g⟩⟩
  let i := T.min' w
  have e : x i ≠ 0 := (mem_filter.mp (T.min'_mem w)).2
  obtain ⟨v,a,h⟩ := t i
  have r : v ⬝ᵥ blend b x = 0 := by rw [u,dotProduct_zero]
  simp only [blend,dotProduct_sum,dotProduct_smul,smul_eq_mul] at r
  rw [sum_eq_single_of_mem i (mem_univ _)] at r
  · exact mul_ne_zero e a r
  intro j _ n
  by_cases f : x j = 0
  · rw [f,zero_mul]
  have l : i ≤ j := T.min'_le _ (mem_filter.mpr ⟨mem_univ _,f⟩)
  rw [h j (lt_of_le_of_ne l n.symm),mul_zero]

theorem capacity [Fintype F] {b : ι → Fin d → F} (t : Separate b) :
    Fintype.card ι ≤ d := by
  have r : Function.Injective (blend b) := by
    intro x y a
    apply sub_eq_zero.mp
    apply kernel_zero t
    simp only [blend,Pi.sub_apply,sub_smul,sum_sub_distrib]
    exact sub_eq_zero.mpr a
  have h := Fintype.card_le_of_injective _ r
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin] at h
  exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp h

#print axioms separate
#print axioms kernel_zero
#print axioms capacity
end Bounds667.Flags
