import ErdosGraph3.BipartiteNearDiagonal
import ErdosGraph3.BipartiteEven
import ErdosGraph3.BipartiteRange

/-!
# A shorter interval at and across the diagonal

Combining the two treatments of the residual matrix yields
R_k(K(2,t+1)) <= tk^2+k for k >= 3 and

    1 <= t <= k+3,  t != k+1.

The omitted parameter makes t(k-1)+1 a square. When k is
even, the parity criterion also covers that parameter.
For q a prime power the diagonal t=q therefore lies in
[q^3+1, q^3+q]. The lower endpoint uses the classical
Lazebnik-Mubayi construction.
-/

namespace Bounds558
open Extremal
variable {k t m p a : ℕ}

theorem next_gap (h : 2 ≤ m) (l : m+3 ≤ t) (u : t ≤ m+4) :
    ¬ IsSquare (t*m+1) := by
  rintro ⟨x,e⟩
  rcases le_or_gt x (m+1) with g|g <;> nlinarith

theorem upper_near (hk : 3 ≤ k) (pos : 0 < t) (u : t ≤ k+3) (skip : t ≠ k+1) :
    Forces k 2 (t+1) (t*k^2+k) := by
  by_cases v : t < k
  · exact upper_all hk pos v
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have irr : ¬ IsSquare (t*m+1) := by
    rcases (show t = m+1 ∨ m+3 ≤ t by omega) with rfl|h
    · exact Trace.gap_nonsquare m (by omega)
    exact next_gap (by omega) h (by omega)
  rw [show t*(m+1)^2+(m+1) = size m t by unfold size top; ring]
  exact uniform (by omega) pos fun _ _ h => h.near irr (by omega)

theorem upper_diagonal (hk : 3 ≤ k) :
    Forces k 2 (k+1) (k^3+k) := by
  rw [show k^3+k = k*k^2+k by ring]
  exact upper_near hk (by omega) (by omega) (by omega)

theorem diagonal_range (hp : p.Prime) (ha : a ≠ 0) (hq : k = p^a) (hk : 3 ≤ k) :
    Bracket k (k+1) (k^3+1) (k^3+k) := by
  refine bracket ?_ (upper_diagonal hk)
  intro n g
  rw [show k^3+1 = k*k^2+1 by ring]
  subst k
  exact same_bound (a := a) (b := a) hp ha rfl g

theorem three_four : Bracket 3 4 28 30 :=
  diagonal_range (a := 1) (by decide : Nat.Prime 3) (by decide) rfl (by decide)

theorem four_five : Bracket 4 5 65 68 :=
  diagonal_range (a := 2) (by decide : Nat.Prime 2) (by decide) rfl (by decide)

theorem five_six : Bracket 5 6 126 130 :=
  diagonal_range (a := 1) (by decide : Nat.Prime 5) (by decide) rfl (by decide)

theorem three_seven_range : Bracket 3 7 55 57 :=
  bracket three_seven (upper_near (k := 3) (t := 6)
    (by decide) (by decide) (by decide) (by decide))

#print axioms upper_near
#print axioms upper_diagonal
#print axioms diagonal_range
#print axioms three_four
#print axioms four_five
#print axioms five_six
#print axioms three_seven_range
end Bounds558
