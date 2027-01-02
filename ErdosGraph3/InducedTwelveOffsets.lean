import ErdosGraph3.InducedTwelveBits

/-!
# Six choices of lengths

Rim lengths start at floor(k/6) and chord lengths start at twice
that. The offsets depend on k modulo six.
-/

noncomputable section
namespace Bounds614.Twelve
open Finset SimpleGraph Real
open scoped Classical

open Subdivision
open Cycles
open Junction (SafeAt share)
open Assembly (Witness)

variable {P Q J : Finset (Fin 12)} {A : Finset (Fin 8)} {k n t m : ℕ}


def residue (k : ℕ) : Fin 6 := ⟨k%6,Nat.mod_lt _ (by decide)⟩

def join (r : Fin 6) := r = 2 ∨ r = 4

instance (r : Fin 6) : Decidable (join r) := by unfold join; infer_instance

def base (i : Fin 12) : ℕ := if i.val < 8 then 1 else 2

def plus : Fin 6 → ℕ := ![0,4,6,9,11,14]

def mark : Fin 12 := 8

/-- Entries for residues two and four include the extra unit on
the first chord, where the identification will take place. -/
def delta : Fin 6 → Fin 12 → ℕ :=
  ![![0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,1,1,1,1],
    ![0,0,0,1,0,0,0,1,2,1,1,1],
    ![0,0,1,1,0,0,1,1,1,2,1,1],
    ![0,1,1,0,1,1,1,1,3,1,1,1],
    ![1,1,1,1,1,1,1,1,1,2,1,2]]

lemma base_positive (i : Fin 12) : 1 ≤ base i := by unfold base; split <;> decide

lemma base_sum : ∑ i, base i = 16 := by decide

lemma plus_eq : ∀ r : Fin 6, plus r = (8*r.val + 2*(r.val%2)+2)/3 := by decide

lemma toll_eq (k : ℕ) : Squares.toll k = 16*(k/6) + plus (residue k) := by
  rw [plus_eq]
  have a := Squares.residue (k/6) (k%6) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at a
  exact a

theorem offsets : ∀ r : Fin 6, ∑ i, delta r i =
    plus r + if join r then 1 else 0 := by decide

def admissible (J : Finset (Fin 12)) (r : Fin 6) : Prop :=
  let d := ∑ i ∈ J, delta r i
  r.val ≤ d ∧ d ≠ r.val+2 ∧ (join r → mark ∈ J → r.val < d)

instance (J : Finset (Fin 12)) (r : Fin 6) : Decidable (admissible J r) := by
  unfold admissible
  dsimp only
  infer_instance

#print axioms base_sum
#print axioms toll_eq
#print axioms offsets
end Bounds614.Twelve
