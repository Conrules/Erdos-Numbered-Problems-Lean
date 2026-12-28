import ErdosGraph3.CubeSlice
import ErdosGraph3.CubeFlips

/-!
# Counting bad restrictions by edits and squares

We compare a system f to a reference system g on the selected
directions. A defect at a word is either a disagreement or a full
square in f with that lower word. Each geometric square contributes
only once to the latter count.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I J : Finset V} {f g : Rules V}

/-- A square is counted at its unique lower word, with its two axes
listed in increasing order. -/
def full (f : Rules V) (i j : V) (x : Finset V) :=
  i < j ∧ i ∉ x ∧ j ∉ x ∧ f i x = 1 ∧ f i (insert j x) = 1 ∧
    f j x = 1 ∧ f j (insert i x) = 1

def defect (J : Finset V) (f g : Rules V) (x : Finset V) :=
  (∃ i ∈ J, f i x ≠ g i x) ∨ ∃ i ∈ J, ∃ j ∈ J, full f i j x

theorem no_defect {x : Finset V} (h : ¬somewhere J (defect J f g) x) :
    (∀ i ∈ J, pin J f x i = pin J g x i) ∧ SquareFree J (pin J f x) := by
  constructor
  · intro i hi
    funext y
    by_contra t
    exact h ⟨y,.inl ⟨i,hi,t⟩⟩
  · intro i hi j hj lt y ni nj a b c d
    apply h
    refine ⟨y,.inr ⟨i,hi,j,hj,lt,by simp [hi,ni],by simp [hj,nj],a,?_,c,?_⟩⟩
    · rw [← paste_add_in hj]
      exact b
    · rw [← paste_add_in hi]
      exact d

theorem defect_bound (J : Finset V) (f g : Rules V) (x : Finset V) :
    ind (defect J f g x) ≤
      (∑ i ∈ J, ind (f i x ≠ g i x)) + ∑ i ∈ J, ∑ j ∈ J, ind (full f i j x) := by
  have el (i : V) (_ : i ∈ J) := ind_nn (f i x ≠ g i x)
  have er (i j : V) (_ : j ∈ J) := ind_nn (full f i j x)
  have eb (i : V) (_ : i ∈ J) := sum_nonneg (er i)
  by_cases h : defect J f g x
  · rw [ind,if_pos h]
    rcases h with ⟨i,hi,t⟩|⟨i,hi,j,hj,t⟩
    · exact (show (1 : ℝ) = ind (f i x ≠ g i x) by simp [ind,t]).trans_le
        ((single_le_sum el hi).trans (le_add_of_nonneg_right (sum_nonneg eb)))
    · exact (show (1 : ℝ) = ind (full f i j x) by simp [ind,t]).trans_le
        (((single_le_sum (er i) hj).trans (single_le_sum eb hi)).trans
          (le_add_of_nonneg_left (sum_nonneg el)))
  · rw [ind,if_neg h]
    exact add_nonneg (sum_nonneg el) (sum_nonneg eb)

variable [Fintype V]

def err (f g : Rules V) (i : V) := (uniform V).E fun x => ind (f i x ≠ g i x)

def sqRate (f : Rules V) (i j : V) := (uniform V).E fun x => ind (full f i j x)

@[simp] theorem sqRate_self (f : Rules V) (i : V) : sqRate f i i = 0 := by
  simp [sqRate,full,ind,(uniform V).const]

theorem sqRate_nn (f : Rules V) (i j : V) : 0 ≤ sqRate f i j :=
  (uniform V).nnE fun _ => ind_nn _

theorem defect_total (J : Finset V) (f g : Rules V) :
    (uniform V).E (fun x => ind (defect J f g x)) ≤
      (∑ i ∈ J, err f g i) + ∑ i ∈ J, ∑ j ∈ J, sqRate f i j := by
  refine ((uniform V).mono (defect_bound J f g)).trans_eq ?_
  rw [(uniform V).add,mean_sum J (fun i x => ind (f i x ≠ g i x)),
    mean_sum J (fun i x => ∑ j ∈ J, ind (full f i j x))]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro i _
  exact mean_sum J (fun j x => ind (full f i j x))

#print axioms no_defect
#print axioms defect_total
end Bounds86
