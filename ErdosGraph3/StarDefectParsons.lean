import ErdosGraph3.StarDefectSmall
import ErdosGraph3.StarPlaneUpper

/-!
# The full square-plus-one formula, including q = 5

This is the solved variant erdos_552.variants.parsons_prime_power_sq_succ
in Formal Conjectures. See T. D. Parsons, Ramsey graphs and block
designs I, Transactions of the AMS 209 (1975), 33–44, Theorem 1.
The proof for q=5 above uses the alternating matchings in a link.
No enumeration of extremal graphs is used.
-/

noncomputable section
namespace Bounds552.Defect
open Finset SimpleGraph Real
open scoped Classical

variable {q m : ℕ}

theorem parsons_prime_power_sq_succ (q : ℕ) (hq : q = 1 ∨ IsPrimePow q) :
    ramsey (q^2 + 1) = q^2 + q + 2 := by
  rcases hq with rfl|h
  · exact two
  exact le_antisymm (upper h.two_le) (Plane.succ_lower h)

theorem value_26 : ramsey 26 = 32 :=
  parsons_prime_power_sq_succ 5 (.inr (isPrimePow_nat_iff _ |>.mpr
    ⟨5,1,by decide,by decide,rfl⟩))

theorem projective (l : 1 < m) : force4 (m^2 + m + 1) ≤ m+1 := by
  apply force4_upper
  intro G g f
  have e : Fintype.card (Fin (m^2+m+1)) = (m+1)*m+1+0 := by
    rw [Fintype.card_fin]; ring
  have t := (regular g e (by omega) f).tiny (by omega) (by decide)
  have a := Int.le_of_dvd (by norm_num) t
  norm_num at a
  omega

theorem exact_threshold (h : IsPrimePow q) : force4 (q^2+q+1) = q+1 :=
  le_antisymm (projective h.two_le) (Plane.full_threshold h)
#print axioms parsons_prime_power_sq_succ
#print axioms value_26
#print axioms projective
#print axioms exact_threshold
end Bounds552.Defect
