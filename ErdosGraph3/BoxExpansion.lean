import ErdosGraph3.BoxBoundary
import ErdosGraph3.BoxSeparation

/-!
# Multiple auxiliary bits in a good-box expansion

Starting with a side of length parameter m, use parameters
t, r and a satisfying Valid. The new length parameters are

* m+t,
* 2m+2j+r for 0 ≤ j < t,
* max(1, floor((2am+a−t−1−3(r−1−i))/(a−1))) for 0 ≤ i < r.

Each input layer has 2^(t+r) copies. Different copies of one
layer and all copies of consecutive layers are separated by a
unit difference in at least one coordinate. Endpoints stay on
the boundary. These conditions suffice for iterated substitution.
-/

namespace Bounds609.Box

structure Expansion {I B : Type} (m : ℕ) (p : I → ℕ) (F : ℤ → B → I → ℤ) : Prop where
  inside : ∀ s, Inside m s → ∀ b i, Inside (p i) (F s b i)
  ends : ∀ s, End m s → ∀ b, ∃ i, End (p i) (F s b i)
  near : ∀ s s' b b', Inside m s → Inside m s' →
    -1 ≤ s'-s → s'-s ≤ 1 → (s ≠ s' ∨ b ≠ b') → ∃ i, Hit (F s b i) (F s' b' i)

abbrev Slots (t r : ℕ) := Option (Fin t ⊕ Fin r)

def sides (m t r a : ℕ) : Slots t r → ℕ
  | none => m+t
  | some (.inl j) => 2*m + 2*j.val + r
  | some (.inr i) => cap m t a i

def expand (m t r a : ℕ) (s : ℤ) (z : Bits t × Bits r) : Slots t r → ℤ
  | none => head s z.1
  | some (.inl j) => main s z.1 z.2 j
  | some (.inr i) => aux m a s z.1 z.2 i

theorem multi (m : ℕ) {t r a : ℕ} (hv : Valid t r a) :
    Expansion m (sides m t r a) (expand m t r a) := by
  constructor
  · rintro s hs ⟨b,e⟩ (_|j|i)
    · exact head_range hs b
    · exact main_range hs b e j
    · exact aux_range m a s b e i
  · rintro s (rfl|rfl) ⟨b,e⟩
    · rcases left m hv b e with h|⟨j,h⟩|⟨i,h⟩
      · exact ⟨none,Or.inl h⟩
      · exact ⟨some (.inl j),Or.inl h⟩
      · exact ⟨some (.inr i),Or.inl h⟩
    · rcases right m hv b e with h|⟨j,h⟩|⟨i,h⟩
      · exact ⟨none,Or.inr h⟩
      · exact ⟨some (.inl j),Or.inr h⟩
      · exact ⟨some (.inr i),Or.inr h⟩
  · rintro s s' ⟨b,e⟩ ⟨b',e'⟩ _ _ hl hu hn
    have hd : s ≠ s' ∨ b ≠ b' ∨ e ≠ e' := by
      by_contra! h
      exact hn.elim (fun h' => h' h.1) (fun h' => h' (Prod.ext h.2.1 h.2.2))
    rcases separate m hv ⟨hl,hu⟩ hd with h|⟨j,h⟩|⟨i,h⟩
    · exact ⟨none,h⟩
    · exact ⟨some (.inl j),h⟩
    · exact ⟨some (.inr i),h⟩

#print axioms multi
end Bounds609.Box
