import ErdosGraph3.StarObstruction
import ErdosGraph3.StarConstruction

/-!
# Exact values at offset three for two-power degrees

A Lean proof of a subfamily of Alcántara's Theorem 1 and
corollary, https://github.com/juanfran/erdos-552-cycle-star/blob/1875435/PROOF.md.
The range below uses a coarser spectral error in return for
a short comparison of triples and finite polynomial estimates.
It includes q = 4^k for every k at least six.

The corresponding minimum-degree threshold for Erdős 85
equals q on the order q(q-1)+4.
-/

noncomputable section
namespace Bounds552
open SimpleGraph
open scoped Classical
variable {m j q k : ℕ}

theorem no_three (odd : Odd m) (large : 2209 ≤ m)
    (lo : (2*j)^2 ≤ m+1) (hi : m+1+5 ≤ (2*j+1)^2)
    (G : SimpleGraph (Fin (m^2+m+4))) (thin : Thin G)
    (b : ∀ x, m+1 ≤ G.degree x) : False := by
  have e : Fintype.card (Fin (m^2+m+4)) = (m+1)*m+1+3 := by
    rw [Fintype.card_fin]
    ring
  exact (regular thin e (by omega) b).impossible_three odd large lo hi

theorem erdos552_three (odd : Odd m) (large : 2209 ≤ m)
    (lo : (2*j)^2 ≤ m+1) (hi : m+1+5 ≤ (2*j+1)^2) :
    ramsey (m^2+3) ≤ m^2+m+4 :=
  ramsey_upper (d := m+1) (by omega) (no_three odd large lo hi)

theorem erdos85_three (odd : Odd m) (large : 2209 ≤ m)
    (lo : (2*j)^2 ≤ m+1) (hi : m+1+5 ≤ (2*j+1)^2) :
    force4 (m^2+m+4) ≤ m+1 :=
  force4_upper (no_three odd large lo hi)

theorem exact_three (hk : k ≠ 0) (hq : q = 2^k) (large : 2210 ≤ q)
    (lo : (2*j)^2 ≤ q) (hi : q+5 ≤ (2*j+1)^2) :
    ramsey ((q-1)^2+3) = (q-1)*q+4 ∧ force4 ((q-1)*q+4) = q := by
  have eq : q-1+1 = q := by omega
  have odd : Odd (q-1) := by
    have ev : Even q := hq.symm ▸ Even.pow_of_ne_zero even_two hk
    obtain ⟨s,hs⟩ := ev
    exact ⟨s-1,by omega⟩
  have e : (q-1)*q+4 = (q-1)^2+(q-1)+4 := by nlinarith
  have b := erdos552_three (m := q-1) (j := j) odd (by omega) (by omega) (by omega)
  have c := erdos85_three (m := q-1) (j := j) odd (by omega) (by omega) (by omega)
  rw [← e] at b c
  rw [eq] at c
  exact ⟨le_antisymm b (column_ramsey hk hq (by omega : 3 < q)),
    le_antisymm c (column_threshold hk hq (by omega : 4 < q))⟩

theorem powers_four (hk : 6 ≤ k) :
    ramsey ((4^k-1)^2+3) = (4^k-1)*4^k+4 ∧ force4 ((4^k-1)*4^k+4) = 4^k := by
  have e : 4^k = 2^(2*k) := by rw [pow_mul]; norm_num
  have b : 2210 ≤ 4^k := le_trans (by decide : 2210 ≤ 4^6)
      (Nat.pow_le_pow_right (by decide) hk)
  obtain ⟨j,hj⟩ := Even.pow_of_ne_zero (even_two : Even (2 : ℕ)) (by omega : k ≠ 0)
  have u : 4^k = (2*j)^2 := by
    rw [e,mul_comm 2 k,pow_mul,hj,two_mul]
  exact exact_three (j := j) (by omega : 2*k ≠ 0) e b u.ge (by nlinarith)

#print axioms erdos552_three
#print axioms erdos85_three
#print axioms exact_three
#print axioms powers_four
end Bounds552
