import ErdosGraph3.StarHalfTurn
import ErdosGraph3.StarOddPeriod
import ErdosGraph3.StarConstruction
import Mathlib.Tactic.IntervalCases

/-!
# Defect two at degrees divisible by four

For a degree d at least eight divisible by four, d-3 must
be a square if a regular counterexample exists. In particular
every multiple of eight is excluded. This gives exact values
at all powers of two starting at eight.

Compare Yi Yu's upper bound for every d at least 14
(https://zenodo.org/records/24764746) and the earlier
case with 51 leaves (https://github.com/zach7036/c4-star-ramsey).
We use Yu's involution count and a different argument for
the odd-cycle case via reduction of integral matrices modulo
two and the ranks of real projections.
-/

noncomputable section
namespace Bounds552
open SimpleGraph Two
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {m k q : ℕ}

theorem Near.two_square (h : Near G m 2) (large : 7 ≤ m) (four : 4 ∣ m+1) :
    ∃ i : ℤ, i^2 = (m:ℤ)-2 := by
  obtain ⟨p,rot⟩ := rotate h.missing
  have a := pow_orderOf_eq_one p
  have b := orderOf_pos p
  rcases Nat.even_or_odd (orderOf p) with ⟨l,e⟩|⟨l,e⟩
  · have c := integer_comm h
    rw [rotate_matrix rot] at c
    rw [e] at a
    exact even_period h rot c a fun bad => by
      have u := orderOf_le_of_pow_eq_one (by omega : 0 < l) bad
      omega
  · rw [e] at a
    have t := odd_period h (by omega) four rot a
    have v : (m:ℤ)-2 ≤ 9 := Int.le_of_dvd (by decide) t
    have u : m = 7 ∨ m = 11 := by omega
    rcases u with rfl|rfl
    · norm_num at t
    · exact ⟨3,by norm_num⟩

theorem Near.no_eight (h : Near G m 2) (eight : 8 ∣ m+1) : False := by
  have four := dvd_trans (by decide : 4 ∣ 8) eight
  obtain ⟨i,e⟩ := h.two_square (by omega) four
  have u : i^2 % 8 = 5 := by omega
  rw [pow_two,Int.mul_emod] at u
  have b := Int.emod_nonneg i (by decide : (8:ℤ) ≠ 0)
  have c := Int.emod_lt_of_pos i (by decide : (0:ℤ) < 8)
  generalize i % 8 = j at *
  interval_cases j <;> norm_num at u

theorem no_two (eight : 8 ∣ m+1) (G : SimpleGraph (Fin (m^2+m+3))) (thin : Thin G)
    (b : ∀ x, m+1 ≤ G.degree x) : False := by
  have e : Fintype.card (Fin (m^2+m+3)) = (m+1)*m+1+2 := by
    rw [Fintype.card_fin]
    ring
  exact (regular thin e (by omega) b).no_eight eight

theorem erdos552_two (eight : 8 ∣ m+1) : ramsey (m^2+2) ≤ m^2+m+3 :=
  ramsey_upper (d := m+1) (by omega) (no_two eight)

theorem erdos85_two (eight : 8 ∣ m+1) : force4 (m^2+m+3) ≤ m+1 :=
  force4_upper (no_two eight)

theorem exact_two (hk : 3 ≤ k) (hq : q = 2^k) :
    ramsey ((q-1)^2+2) = (q-1)*q+3 ∧ force4 ((q-1)*q+3) = q := by
  have e : 8 ≤ q := hq.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have a : 8 ∣ q-1+1 := by
    rw [Nat.sub_add_cancel (by omega),hq]
    exact pow_dvd_pow (2:ℕ) hk
  have b := erdos552_two a
  have c := erdos85_two a
  have z : q-1+1 = q := by omega
  have v : (q-1)*q+3 = (q-1)^2+(q-1)+3 := by nlinarith
  rw [← v] at b c
  rw [z] at c
  exact ⟨le_antisymm b (column_ramsey (by omega : k ≠ 0) hq (by omega : 2 < q)),
    le_antisymm c (column_threshold (by omega : k ≠ 0) hq (by omega : 3 < q))⟩

theorem fifty_one : ramsey 51 = 59 ∧ force4 59 = 8 :=
  exact_two (k := 3) le_rfl rfl

#print axioms Near.two_square
#print axioms erdos552_two
#print axioms erdos85_two
#print axioms exact_two
#print axioms fifty_one
end Bounds552
