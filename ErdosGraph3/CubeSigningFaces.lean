import ErdosGraph3.CubeSigningRules

/-!
# Eliminating monochromatic and alternating squares

Products of four signs are negative. In particular there is
no square on which both opposite pairs are constant. This
also removes the alternating term in the degree identity.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Signing

open Bounds86.Weights Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {x : Finset (Fin n)} {f : Word → ℤ}
  {g : Rules (Fin n)} {H : Graph n}

theorem OddFaces.vary (h : OddFaces g) (ne : i ≠ j) (x : Finset (Fin n)) :
    ¬ ((g i x = 1 ↔ g i (toggle j x) = 1) ∧
       (g j x = 1 ↔ g j (toggle i x) = 1)) := by
  rintro ⟨a,b⟩
  have t := h i j ne x
  by_cases u : g i (toggle j x) = 1 <;> by_cases v : g j (toggle i x) = 1 <;>
    norm_num [sign,a,b,u,v] at t

theorem OddFaces.compl (h : OddFaces g) : OddFaces (other g) := by
  intro i j ne x
  simp only [other,sign_other]
  linarith only [h i j ne x]

theorem OddFaces.off (h : OddFaces g) (ne : i ≠ j) : whole g i j = 0 := by
  have t (x) : ¬ both g i j x := by
    simp only [both,twin_iff]
    exact fun ⟨⟨a,b⟩,c,d⟩ => h.vary ne x ⟨iff_of_true a b,iff_of_true c d⟩
  simp [whole,prob,ind,t,(uniform _).const]

theorem OddFaces.diagonal (h : OddFaces g) (b : Blind univ g) : area g = mass g := by
  unfold area pairs mass
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem i (mem_univ _),whole_self b]
  exact fun j _ t => h.off t.symm

theorem OddFaces.total (h : OddFaces g) (b : Blind univ g) :
    area g + area (other g) = n := by
  rw [h.diagonal b,h.compl.diagonal (other_blind b),mass_other]

theorem OddFaces.stripes (h : OddFaces g) : pairs (alternates g) univ = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have t (x) : ¬ stripedPair g i j x := by
    rintro ⟨a,b,c⟩
    by_cases ne : i = j
    · subst j; exact c Iff.rfl
    exact h.vary ne x ⟨a,b⟩
  simp [alternates,prob,ind,t,(uniform _).const]

end Signing

#print axioms Signing.OddFaces.vary
#print axioms Signing.OddFaces.total
#print axioms Signing.OddFaces.stripes
end Bounds86
