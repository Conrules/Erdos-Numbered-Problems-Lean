import ErdosGraph3.InducedNineFourth

/-!
# The location of the fourth interval

The arithmetic condition for the nine-path construction misses
only the equality 4n+8 = 13k+1 above the real-valued threshold.
-/

noncomputable section
namespace Bounds614.Nine
open Finset SimpleGraph Real
open scoped Classical

open Sum (inl inr)
open Assembly (Witness)
open Subdivision
open Junction (SafeAt share)

variable {P : Finset Cell} {A : Finset Branch} {j i : Fin 3}
  {k n m t r : ℕ}

variable {p : 40 ≤ k}

theorem jump :
    k + lengthSum k ≤ n+2 ↔ 13*k ≤ 4*n+8 ∧ 4*n+8 ≠ 13*k+1 := by
  have v : (residue k).val = k%4 := rfl
  unfold lengthSum
  generalize residue k = a at v ⊢
  fin_cases a <;> simp [extra] at v ⊢ <;> omega

theorem above (p : 3000 ≤ k) (l : 13*k ≤ 4*n+8) (e : 4*n+8 ≠ 13*k+1)
    (u : 11*n+33 < 38*k) :
    IsLeast (Orders n k) (n.choose 2 - (target n k + 4)) :=
  nine_exact p (jump.mpr ⟨l,e⟩) u

/-- At the remaining boundary the two adjacent formulas differ by one edge. -/
theorem boundary (p : 3000 ≤ k) (h : 4*n+8 = 13*k+1) :
    (∀ m ∈ Orders n k, n.choose 2 - (target n k + 4) ≤ m) ∧
    n.choose 2 - (target n k + 3) ∈ Orders n k := by
  constructor
  · intro m i
    obtain ⟨G,g,t⟩ := orders_iff.mp i
    have b := Window.fifth_barrier g p (by simp; omega)
    rw [card_univ,Fintype.card_fin] at b
    omega
  obtain ⟨G,g,t⟩ := Assembly.realize (tetra_witness (n:=n) (k:=k) (by omega) (by omega))
  have b := capacity G univ
  rw [card_univ,Fintype.card_fin] at b
  exact orders_iff.mpr ⟨G,g,by omega⟩

#print axioms jump
#print axioms above
#print axioms boundary
end Bounds614.Nine
