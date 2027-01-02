import ErdosGraph3.LocalFlagStrings
import Mathlib.Data.Finset.Sort

/-!
# Counting samples with a prescribed consistent subsequence

List the specified positions in increasing order, then record
all remaining entries. The resulting representation determines
the sample even if some flags coincide.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

namespace Board
variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

variable (B : Board X q N)

def compatible (c : Fin n → B.Flag) (T : Finset (Fin n)) :=
  ∀ i ∈ T, ∀ j ∈ T, i < j → B.I (c i).1.1 (c j).1.2 → B.I (c j).1.1 (c i).1.2

def bad (T : Finset (Fin n)) := univ.filter fun c => B.compatible c T

lemma bad_mem {T : Finset (Fin n)} {c : Fin n → B.Flag} :
    c ∈ B.bad T ↔ B.compatible c T := by simp [bad]

theorem bad_card {T : Finset (Fin n)} (t : #T = m) :
    #(B.bad T) ≤ #(B.strings (fun _ => univ) m) * Fintype.card B.Flag^(n-m) := by
  let R : Finset (Fin n) := univ \ T
  let g := T.orderEmbOfFin t
  let F : (Fin n → B.Flag) → (Fin m → B.Flag) × (R → B.Flag) :=
    fun c => (c ∘ g,fun z => c z.val)
  have j (i : Fin m) : g i ∈ T := T.orderEmbOfFin_mem t i
  have a : Set.MapsTo F (B.bad T) (↑(B.strings (fun _ => univ) m ×ˢ (univ : Finset (R → B.Flag)))) := by
    intro c w
    refine mem_product.mpr ⟨B.strings_mem.mpr ⟨?_,?_⟩,mem_univ _⟩
    · exact fun _ => B.eligible_mem.mpr (mem_univ _)
    intro i l b
    exact (B.bad_mem.mp w) (g i) (j i) (g l) (j l) (g.strictMono b)
  have r : Function.Injective F := by
    intro c d e
    funext x
    by_cases i : x ∈ T
    · have v : x ∈ Set.range g := by unfold g; rw [T.range_orderEmbOfFin t];exact i
      obtain ⟨y,rfl⟩ := v
      exact congrFun (congrArg Prod.fst e) y
    have b : x ∈ R := mem_sdiff.mpr ⟨mem_univ _,i⟩
    exact congrFun (congrArg Prod.snd e) ⟨x,b⟩
  have h := card_le_card_of_injOn F a r.injOn
  have e : #R = n-m := by rw [show R = univ \ T by rfl,
    card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,t]
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_coe,e] at h
  exact h

end Board

#print axioms Board.bad_card
end Bounds667.Flags
