import ErdosGraph3.BoxCheck
import ErdosGraph3.BoxLower

/-!
# Array form of the certificates

Index m−1 holds the record for the side m. The last step
of the checker compares the computed first cost to the one
appearing in the statement of the lower bound.
-/

namespace Bounds609.Box

def rows (T : Array Choice) : Plan := fun m => T[m-1]?.getD ⟨0,0,0,0⟩

def verified (n d : ℕ) (T : Array Choice) :=
  decide (0 < n) && checked n (rows T) && decide (width n (rows T) 1 = d)

variable {n d k : ℕ} {T : Array Choice}

theorem of_table (h : verified n d T) : Lift n 1 d := by
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← h.2]
  exact certificate h.1.1 h.1.2 (by decide)

theorem table_lower (h : verified n d T) (hk : d ≤ k) : 2*n+1 ≤ f k := by
  have he := of_table h
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at h
  exact he.lower h.1.1 hk

#print axioms table_lower
end Bounds609.Box
