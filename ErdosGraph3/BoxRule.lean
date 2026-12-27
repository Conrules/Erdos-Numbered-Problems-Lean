import ErdosGraph3.BoxCompose
import Mathlib.Algebra.BigOperators.Fin

/-!
# Recursion on the side length

A long enough side costs one colour. The substitution rule
adds the costs of all output sides without a rounding term.
-/

namespace Bounds609.Box
open Finset
variable {n m t r a k : ℕ}

def fold (n : ℕ) (s : ℤ) := if s ≤ 2*(n:ℤ) then s else 2*(n:ℤ) - s%2

theorem leaf (hn : 0 < n) (h : n ≤ m) : Lift n m 1 := by
  refine ⟨by decide,fun s _ _ => fold n s,?_⟩
  constructor
  · intro s hs b i
    unfold Inside fold at *
    split <;> omega
  · intro s hs b
    refine ⟨0,?_⟩
    unfold End fold at *
    split <;> omega
  · intro s s' b b' hs hs' hl hu he
    have hh : b = b' := by ext i; exact Fin.elim0 i
    have hl' : s ≠ s' := he.resolve_right (not_not.mpr hh)
    refine ⟨0,?_⟩
    unfold Hit fold
    split_ifs <;> omega

def costs (k : ℕ) (u : Fin t → ℕ) (v : Fin r → ℕ) : Slots t r → ℕ
  | none => k
  | some (.inl j) => u j
  | some (.inr i) => v i

theorem rule (hv : Valid t r a) (hk : Lift n (m+t) k)
    (u : Fin t → ℕ) (v : Fin r → ℕ)
    (hu : ∀ j, Lift n (2*m+2*j.val+r) (u j))
    (hw : ∀ i, Lift n (cap m t a i) (v i)) :
    Lift n m (k + ((∑ j, u j) + ∑ i, v i)) := by
  have hs (i : Slots t r) : Lift n (sides m t r a i) (costs k u v i) := by
    rcases i with _|j|i
    · exact hk
    · exact hu j
    · exact hw i
  have hi : 0 < Fintype.card (Slots t r) := Fintype.card_pos
  have hb : Fintype.card (Bits t × Bits r) = 2^(Fintype.card (Slots t r)-1) := by
    rw [Fintype.card_prod,bits_card,bits_card,← pow_add]
    simp [Slots]
  have he := assemble (multi m hv) hi hb hs
  rwa [Fintype.sum_option,Fintype.sum_sum_type] at he

/-- The elementary step of Zhu in this notation. -/
theorem split (h : Lift n (m+1) k) {l : ℕ} (g : Lift n (2*m) l) :
    Lift n m (k+l) := by
  have hv : Valid 1 0 2 := ⟨by decide,by decide,by omega⟩
  have ht := rule (m := m) hv h (fun _ => l) (fun _ => 0)
    (fun j => by
      have hj : j.val = 0 := by omega
      simpa [hj] using g)
    (fun i => Fin.elim0 i)
  simpa using ht

#print axioms rule
#print axioms split
end Bounds609.Box
