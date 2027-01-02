import ErdosGraph3.LocalFlagVariance
import Mathlib.Data.Nat.Log

/-!
# Maintaining the permitted first coordinates

Each second coordinate y has a set of possible partners.
Adding a flag cuts down precisely those sets indexed by its
incidences. We use dyadic levels of their sizes.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

abbrev State (X : Type) := X → Finset X

variable {X : Type} [Fintype X] {q N L h j k m n u : ℕ} {A T U : Finset X} {x y z : X}

def level (S : State X) (j : ℕ) := univ.filter (fun y => 2^j ≤ #(S y))

lemma level_mem {S : State X} : y ∈ level S j ↔ 2^j ≤ #(S y) := by simp [level]

lemma level_anti (S : State X) : Antitone (level S) := fun _ _ l _ e =>
  level_mem.mpr ((Nat.pow_le_pow_right (by decide : 0 < 2) l).trans (level_mem.mp e))

lemma level_mono {S T : State X} (a : S ≤ T) (j : ℕ) : level S j ⊆ level T j :=
  fun _ e => level_mem.mpr ((level_mem.mp e).trans (card_le_card (a _)))

namespace Board
variable (B : Board X q N)

def eligible (S : State X) := univ.filter fun f : B.Flag => f.1.1 ∈ S f.1.2

lemma eligible_mem {S : State X} {f : B.Flag} : f ∈ B.eligible S ↔ f.1.1 ∈ S f.1.2 := by
  simp [eligible]

def update (S : State X) (f : B.Flag) : State X :=
  fun y => if B.I f.1.1 y then nbr B.I (S y) f.1.2 else S y

lemma update_sub (S : State X) (f : B.Flag) : B.update S f ≤ S := by
  intro y
  unfold update
  split
  · exact filter_subset _ _
  exact Subset.rfl

lemma update_mem {S : State X} {f : B.Flag} :
    z ∈ B.update S f y ↔ z ∈ S y ∧ (B.I f.1.1 y → B.I z f.1.2) := by
  by_cases e : B.I f.1.1 y <;> simp [update,e,B.symm f.1.2 z]

lemma dyadic (w : N ≤ 2^L) {S : State X} {f : B.Flag} (a : f ∈ B.eligible S) :
    ∃ j ∈ range (L+1), f.1.2 ∈ level S j ∧ #(S f.1.2) < 2^(j+1) := by
  have t := card_pos.mpr ⟨_,B.eligible_mem.mp a⟩
  let j := Nat.log 2 #(S f.1.2)
  have u : 2^j ≤ #(S f.1.2) := Nat.pow_log_le_self 2 t.ne'
  have p := u.trans ((card_le_univ _).trans (B.size.trans w))
  have h : j ≤ L := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p
  exact ⟨j,mem_range.mpr (by omega),level_mem.mpr u,
    Nat.lt_pow_succ_log_self (by decide) _⟩
end Board

#print axioms level_anti
#print axioms level_mono
#print axioms Board.update_sub
#print axioms Board.update_mem
#print axioms Board.dyadic
end Bounds667.Flags
