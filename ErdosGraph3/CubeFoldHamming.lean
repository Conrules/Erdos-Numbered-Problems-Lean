import ErdosGraph3.CubeFoldBlock

/-!
# Perfect blocks of every Hamming length

Assign the nonzero binary vectors of length k to the
directions. A word is marked if the sum of its selected
labels is zero. One flip corrects any nonzero sum.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Fold

open Bounds86.Weights Bounds86.Signing

variable {w v : List ℕ} {m n p q : ℕ}

abbrev Binary (k : ℕ) := Fin k → ZMod 2

variable {k : ℕ}

theorem cancel (a : Binary k) : a+a = 0 := by
  funext i
  exact (show ∀ x : ZMod 2, x+x = 0 by decide) _

abbrev Labels (p k : ℕ) := Fin p ≃ {a : Binary k // a ≠ 0}

def labelMap (e : p+1 = 2^k) : Labels p k :=
  Fintype.equivOfCardEq (by
    change Fintype.card (Fin p) = Fintype.card {a : Binary k // ¬ a = 0}
    rw [Fintype.card_subtype_compl (fun a : Binary k => a = 0),
      Fintype.card_subtype_eq,Fintype.card_fin]
    unfold Binary
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]
    omega)

def syndrome (L : Labels p k) (x : Word) := ∑ i : Fin p, if x i then (L i).val else 0

theorem shift (L : Labels p k) (i : Fin p) (x : Word) :
    syndrome L (flip i x) = syndrome L x + (L i).val := by
  have t (j : Fin p) : (if flip i x j then (L j).val else 0) =
      (if x j then (L j).val else 0) + (if j = i then (L i).val else 0) := by
    by_cases e : j = i
    · subst j
      cases h : x i <;> simp [Signing.flip,h,cancel]
    simp [Signing.flip,show j.val ≠ i.val from fun h => e (Fin.ext h),e]
  simp only [syndrome,t,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

def hamming (L : Labels p k) : Word → Bool := fun x => decide (syndrome L x = 0)

theorem perfect (L : Labels p k) : Perfect p (hamming L) := by
  constructor
  · intro x h i
    have e : syndrome L x = 0 := of_decide_eq_true h
    simp [hamming,shift,e,(L i).property]
  intro x h
  have e : syndrome L x ≠ 0 := by simpa [hamming] using h
  obtain ⟨i,u⟩ := L.surjective ⟨_,e⟩
  have w : (L i).val = syndrome L x := congrArg Subtype.val u
  refine ⟨i,by simp [hamming,shift,w,cancel],?_⟩
  intro j c
  have z : syndrome L x + (L j).val = 0 := by simpa [hamming,shift] using c
  exact L.injective (Subtype.ext (add_left_cancel (z.trans (by rw [w,cancel]))))

theorem block (e : p+1 = 2^k) : ∃ C, Perfect p C := ⟨_,perfect (labelMap e)⟩

end Fold

#print axioms Fold.shift
#print axioms Fold.perfect
#print axioms Fold.block
end Bounds86
