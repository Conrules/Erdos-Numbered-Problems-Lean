import ErdosGraph3.RamseyShapeSix
import ErdosGraph3.RamseyBinsSmall
import ErdosGraph3.HyperRamseyBase

/-!
# The six-to-seven step with unequal targets

The eight-leaf test applies to the first colour, and the
nine-leaf test to the second. If one of the two input targets
is at least seven, a swap of the two colours puts it second.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r : ℕ} {i j : Fin n} {x y z : Word n}
  {S T L R A B U W : Finset (Word n)} {D E : Finset (Fin n)}
  {p q t u v w : Shape}

variable {C V : Type} {c : Finset (Fin n) → C} {z₀ : C} {F : Shape → Option C}

variable {d : Finset V → Bool} {a : Bool} {h : Finset (Fin n) → Bool}

def flip (d : Finset V → Bool) (S : Finset V) := !d S

lemma Avoid.flip (y : Avoid d r k a) : Avoid (Step.flip d) r k (!a) := by
  intro S i g
  apply y S i
  intro E l m
  simpa [Step.flip] using congrArg Bool.not (g E l m)

theorem asymmetric (x : 6 ≤ k) (y : 7 ≤ m) (i : Avoid h 6 k true)
    (j : Avoid h 6 m false) :
    Avoid (route (by_shape six) h) 7 (k+2) true ∧
    Avoid (route (by_shape six) h) 7 (m+2) false :=
  ⟨red_six.step (free _) (by decide) (by omega) i,
    blue_six.step (free _) (by decide) (by omega) j⟩

def Off (V : Type) (r k m : ℕ) :=
  ∃ d : Finset V → Bool, Avoid d r k true ∧ Avoid d r m false

lemma Off.symm (g : Off V r k m) : Off V r m k := by
  obtain ⟨d,i,j⟩ := g
  exact ⟨flip d,j.flip,i.flip⟩

lemma Off.weaken {s z : ℕ} (g : Off V r k m) (i : k ≤ s) (j : m ≤ z) :
    Off V r s z := by
  obtain ⟨d,a,b⟩ := g
  exact ⟨d,a.up i,b.up j⟩

lemma Off.tiny [Fintype V] (g : Off V r r r) : Fintype.card V < r := by
  obtain ⟨d,a,b⟩ := g
  by_contra! v
  rw [←card_univ] at v
  obtain ⟨S,_,l⟩ := exists_subset_card_eq v
  have w : MonoOn r d S (d S) := by
    intro E i j
    rw [eq_of_subset_of_card_le i (l.trans j.symm).le]
  cases e : d S
  · exact b _ l (e ▸ w)
  exact a _ l (e ▸ w)

theorem six_to_seven (x : 6 ≤ k) (y : 6 ≤ m) (g : Off (Fin n) 6 k m) :
    Off (Word n) 7 (k+2) (m+2) := by
  by_cases b : 7 ≤ m
  · obtain ⟨h,i,j⟩ := g
    exact ⟨_,asymmetric x b i j⟩
  by_cases a : 7 ≤ k
  · obtain ⟨h,i,j⟩ := g.symm
    exact Off.symm ⟨_,asymmetric y a i j⟩
  obtain rfl : k = 6 := by omega
  obtain rfl : m = 6 := by omega
  have w := g.tiny
  rw [Fintype.card_fin] at w
  have s : Fintype.card (Word n) ≤ 32 := by
    simpa [Word] using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 5))
  obtain ⟨d,h⟩ := Bins.small s
  exact ⟨d,h true,h false⟩

#print axioms asymmetric
#print axioms six_to_seven
end Bounds562.Step
