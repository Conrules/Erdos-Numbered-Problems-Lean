import ErdosGraph3.HyperRamseyBase
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-!
# Lopsided dependence for two-colour constraints

One event forbids just one constant assignment on a block. Changing
the variables of a realized event cannot create a new event of the
same colour. This permits deleting only opposite-colour neighbours
in the counting argument.
-/

noncomputable section
namespace RamseyGaps.Lopsided
open Finset Real
open scoped Classical

abbrev Event (V : Type) := Finset V × Bool

variable {V : Type} {S T U X Y : Finset V} {A B : Event V}
  {F G H : Finset (Event V)} {b d k n r : ℕ} {p q : ℝ}

def Occurs (A : Event V) (T : Finset V) : Prop :=
  ∀ x ∈ A.1, x ∈ T ↔ A.2 = true

def good (S : Finset V) (G : Finset (Event V)) :=
  S.powerset.filter (fun T => ∀ A ∈ G, ¬ Occurs A T)

def far (G : Finset (Event V)) (A : Event V) :=
  G.filter (fun B => A.2 = B.2 ∨ Disjoint A.1 B.1)

def change (A : Event V) (T U : Finset V) := T \ A.1 ∪ U

lemma mem_good : T ∈ good S G ↔ T ⊆ S ∧ ∀ B ∈ G, ¬ Occurs B T := by
  simp [good]

lemma retained (h : Occurs A T) (u : U ⊆ A.1) (i : B ∈ far G A)
    (e : Occurs B (change A T U)) : Occurs B T := by
  intro x j
  by_cases y : x ∈ A.1
  · have v := (mem_filter.mp i).2.resolve_right
      (fun w => disjoint_left.mp w y j)
    rw [h x y,v]
  have b : x ∉ U := fun a => y (u a)
  simpa [change,y,b] using e x j

lemma switches (w : A.1 ⊆ S) (j : T ∈ good S G) (h : Occurs A T) (u : U ⊆ A.1) :
    change A T U ∈ good S (far G A) := by
  obtain ⟨v,g⟩ := mem_good.mp j
  exact mem_good.mpr ⟨union_subset (sdiff_subset.trans v) (u.trans w),
    fun B i e => g B (mem_filter.mp i).1 (retained h u i e)⟩

lemma decode (u : U ⊆ A.1) : change A T U ∩ A.1 = U := by
  ext x
  by_cases i : x ∈ A.1
  · simp [change,i]
  simp [i,show x ∉ U from fun a => i (u a)]

lemma recover (u : U ⊆ A.1) (v : Y ⊆ A.1) (a : Occurs A T) (b : Occurs A X)
    (e : change A T U = change A X Y) : T = X ∧ U = Y := by
  constructor
  · ext x
    by_cases i : x ∈ A.1
    · rw [a x i,b x i]
    simpa [change,i,show x ∉ U from fun j => i (u j),show x ∉ Y from fun j => i (v j)]
      using (show x ∈ change A T U ↔ x ∈ change A X Y by rw [e])
  rw [←decode (T := T) u,e,decode v]

#print axioms switches
#print axioms recover
end RamseyGaps.Lopsided
