import ErdosGraph3.InducedPetersenFormula

/-!
# The first six thresholds for arbitrary order

Even when n is too large for the full edge formula proved here,
we can decide exactly which savings up to six are attainable.
No upper bound on n is imposed in these equivalences.
-/

noncomputable section
namespace Bounds614.Petersen
open Finset SimpleGraph Real
open scoped Classical

variable {k n r : ℕ}

theorem attainable (p : 120 ≤ k) (l : k+1 ≤ n) :
    Assembly.Witness k n (target n k + correction n k) := by
  rw [correction]
  split
  · rename_i h
    exact petersen_witness (by omega) h
  split
  · rename_i h
    exact Twelve.twelve_witness p h
  split
  · rename_i h
    exact Nine.nine_witness (by omega) (Nine.jump.mpr h)
  exact Subdivision.witness (by omega) l

/-- Attain at least r edges of improvement on the clique and
pendant edges in the complement. Orders is the set of feasible
edge counts in the original maximum-degree problem. -/
def saves (n k r : ℕ) :=
  ∃ m ∈ Orders n k, m + target n k + r ≤ n.choose 2

theorem savings_iff (p : 3000 ≤ k) (a : 1 ≤ r) (b : r ≤ 6) :
    saves n k r ↔ r ≤ correction n k := by
  constructor
  · rintro ⟨m,h,u⟩
    by_cases v : 4*k ≤ n+4
    · rwa [correction,if_pos v]
    have t := (through_sixth p (n:=n) (by omega)).2 h
    change n.choose 2 - (target n k + correction n k) ≤ m at t
    omega
  intro h
  have l : k+1 ≤ n := by
    unfold correction at h
    split_ifs at h <;> omega
  obtain ⟨G,v,w⟩ := Assembly.realize (attainable (by omega) l)
  have y := capacity G univ
  rw [card_univ,Fintype.card_fin,w] at y
  exact ⟨n.choose 2 - (target n k + correction n k),
    orders_iff.mpr ⟨G,v,by omega⟩,by omega⟩

theorem sixth_iff (p : 3000 ≤ k) : saves n k 6 ↔ 4*k ≤ n+4 := by
  rw [savings_iff p (by decide) le_rfl]
  unfold correction
  split_ifs <;> omega

#print axioms attainable
#print axioms savings_iff
#print axioms sixth_iff
end Bounds614.Petersen
