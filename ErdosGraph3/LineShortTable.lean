import ErdosGraph3.LineCertificate

/-!
# Five rational witnesses at the first even times

The time j stands for the pair of line diameters 2j and 2j+1.
The five certificates cover diameters 4 to 13, including both
parities at each scale.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

theorem save_2 : Saving 2 1 36 := by
  refine ⟨3/5,269/2000,73/20,?_⟩
  constructor <;> norm_num [budgetAt,Screen.shortCost]

theorem save_3 : Saving 3 1 15 := by
  refine ⟨6/5,13/125,61/20,?_⟩
  constructor <;> norm_num [budgetAt,Screen.shortCost]

theorem save_4 : Saving 4 1 9 := by
  refine ⟨7/4,83/1000,13/5,?_⟩
  constructor <;> norm_num [budgetAt,Screen.shortCost]

theorem save_5 : Saving 5 1 6 := by
  refine ⟨9/4,67/1000,231/100,?_⟩
  constructor <;> norm_num [budgetAt,Screen.shortCost]

theorem save_6 : Saving 6 1 5 := by
  refine ⟨14/5,57/1000,21/10,?_⟩
  constructor <;> norm_num [budgetAt,Screen.shortCost]
#print axioms save_2
#print axioms save_3
#print axioms save_4
#print axioms save_5
#print axioms save_6
end Bounds934
