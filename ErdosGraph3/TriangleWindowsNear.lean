import ErdosGraph3.TriangleWindowsMany

/-!
# One index serving both parts of Erdős 544

Choose d with 4 d² ≤ m and 8 d³ ≤ log(m+2)−1. There is
an index k in [m,m+2m/d] where the gap is at least the
benchmark and at most k/d.
-/

noncomputable section
namespace Bounds544
open Finset Real Filter RamseyGaps
open scoped Classical

variable {k l m n r a b d N M : ℕ} {c h t x y ε : ℝ} {A : Finset ℕ}

lemma scale (p : 1 ≤ d) : cap d d * d ≤ 8*(d:ℝ)^3 := by
  have e : (1:ℝ) ≤ d := by exact_mod_cast p
  unfold cap
  linarith only [mul_nonneg (sq_nonneg (d:ℝ)) (sub_nonneg.mpr e)]

lemma control (p : 2 ≤ k) (q : 1 ≤ d) (r : 8*(d:ℝ)^3 ≤ L k)
    (u : cost k ≤ cap d d) : gap k * d ≤ k := by
  have z : 0 < k := by omega
  have a := (div_le_iff₀ (show 0 < (k:ℝ) by positivity)).mp u
  apply le_of_mul_le_mul_right _ (L_pos p)
  linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left ((scale q).trans r) (Nat.cast_nonneg (α := ℝ) k)]

theorem nearby (p : 2 ≤ m) (q : 1 ≤ d) (s : 4*d*d ≤ m) (r : 8*(d:ℝ)^3 ≤ L m) :
    ∃ k, m ≤ k ∧ d*(k-m) ≤ 2*m ∧ benchmark d ≤ gap k ∧ gap k*d ≤ k := by
  let l := m/d + 1
  have a : 4*d ≤ m/d := (Nat.le_div_iff_mul_le q).mpr s
  have b : m ≤ d*l := by
    rw [mul_comm]
    exact le_of_lt (by simpa [l,mul_comm,add_mul] using Nat.lt_mul_div_succ m q)
  obtain ⟨k,v,w,j,t⟩ := exists_good p q b (show 4*d ≤ l by unfold l;omega)
  refine ⟨k,v,?_,j,control (p.trans v) q (r.trans (L_mono v)) t⟩
  apply le_trans (Nat.mul_le_mul_left d (show k-m ≤ l by omega))
  have h := Nat.mul_div_le m d
  have i : d ≤ m := by nlinarith
  unfold l
  rw [mul_add,mul_one]
  omega

#print axioms scale
#print axioms control
#print axioms nearby
end Bounds544
