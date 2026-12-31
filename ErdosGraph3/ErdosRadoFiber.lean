import ErdosGraph3.HyperRamseyBase
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# One step of the Erdős–Rado refinement

After choosing the next vertex x, record only the colours of
extensions containing x and r old vertices. The next tail pays
for precisely choose(i,r) bits when there are i old vertices.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

variable {V : Type} [LinearOrder V] {S T U P E : Finset V}
  {x y z : V} {i j k m n r : ℕ} {c : Finset V → Bool}

omit [LinearOrder V] in
lemma coarse {W : Type} [Fintype W] [Nonempty W] (T : Finset V) (f : V → W) :
    ∃ U ⊆ T, #T ≤ Fintype.card W * #U ∧ ∀ y ∈ U, ∀ z ∈ U, f y = f z := by
  let g := fun a : W => T.filter (fun y => f y = a)
  obtain ⟨a,_,l⟩ := exists_max_image univ (fun w => #(g w)) univ_nonempty
  refine ⟨g a,filter_subset _ _,?_,?_⟩
  · have e := card_eq_sum_card_fiberwise (s := T) (t := univ) (f := f) (fun _ _ => mem_univ _)
    rw [e]
    refine (sum_le_sum l).trans ?_
    rw [sum_const,smul_eq_mul,card_univ]
  intro y u z v
  exact (mem_filter.mp u).2.trans (mem_filter.mp v).2.symm

lemma refine_tail (S T : Finset V) (x : V) (r : ℕ) (c : Finset V → Bool) :
    ∃ U ⊆ T, #T ≤ 2^((#S).choose r) * #U ∧
      ∀ E ⊆ S, #E = r → ∀ y ∈ U, ∀ z ∈ U, c (insert y (insert x E)) = c (insert z (insert x E)) := by
  let f := fun y : V => fun E : S.powersetCard r => c (insert y (insert x E.val))
  obtain ⟨U,h,w,g⟩ := coarse T f
  refine ⟨U,h,?_,?_⟩
  · simpa [Fintype.card_fun,card_powersetCard] using w
  intro E i e y u z v
  exact congrFun (g y u z v) ⟨E,mem_powersetCard.mpr ⟨i,e⟩⟩

#print axioms coarse
#print axioms refine_tail
end Bounds562.Rado
