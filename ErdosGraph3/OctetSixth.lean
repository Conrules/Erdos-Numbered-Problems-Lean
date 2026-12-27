import ErdosGraph3.OctetEnvelope

/-!
# A sixth-order count under an agreement cap

Count copies with ordered poles and an unordered set of four
middle vertices. At agreement at most 2d and d ≥ 18 the bound
  8nd(d-18)⁴ < 8⁴ · 15³ · totalCopies
is strict even at d = 18. The estimate with gap(d,K) allows
other caps, or a target size for a robust set of poles.
-/

noncomputable section
namespace Bounds811.Octet
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [Nonempty V] {c : V → V → I} {d K : ℕ}

theorem below_mean (hc : Balanced c d) (hd : 0 < d) (hk : 3 ≤ K)
    (hu : ∀ x y, x ≠ y → agreement c x y ≤ K) {B : V → V → Finset V}
    (no : ∀ x y, ¬ Avoiding c x y (B x y)) {r s : ℝ} (hs : 0 < s)
    (hg : 16*K*(d:ℝ)*r < s*gap d K) :
    (Fintype.card V:ℝ)*8*d*r < s*offsum (fun x y => (#(B x y):ℝ)) := by
  have pos : 0 < (Fintype.card V:ℝ)*8*d := by positivity
  have low := mul_lt_mul_of_pos_left hg pos
  have high := mul_le_mul_of_nonneg_left (cap_cost hc hk hu no) hs.le
  have k : 0 < K := by omega
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 16*(K:ℝ)*d by positivity)
  linarith only [low,high]

private theorem amplify {P r s H N : ℝ}
    (hp : 0 < P) (hr : 0 ≤ r) (hs : 0 < s) (lo : P*r < s*H)
    (hi : H^4 ≤ P^3*15^3*N) :
    P*r^4 < s^4*15^3*N := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ P^3 by positivity)
  calc
    _ = (P*r)^4 := by ring
    _ < (s*H)^4 := pow_lt_pow_left₀ lo (by positivity) (by decide)
    _ = s^4 * H^4 := mul_pow _ _ _
    _ ≤ s^4 * (P^3*15^3*N) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

theorem cap_count (hc : Balanced c d) (hd : 0 < d) (hk : 3 ≤ K)
    (hu : ∀ x y, x ≠ y → agreement c x y ≤ K) {r s : ℕ}
    (hs : 0 < s) (hg : 16*K*(d:ℝ)*r < s*gap d K) :
    Fintype.card V * 8 * d * r^4 < s^4 * 15^3 * totalCopies c := by
  obtain ⟨B,no,hi⟩ := cover_all hc
  have lo := below_mean hc hd hk hu no (Nat.cast_pos.mpr hs) hg
  have t := amplify (by positivity) (Nat.cast_nonneg r) (Nat.cast_pos.mpr hs) lo hi
  exact_mod_cast t

theorem gap_two (hd : 18 ≤ d) :
    16*((2*d:ℕ):ℝ)*d*((d-18:ℕ):ℝ) < 8*gap d (2*d) := by
  have h : 18 ≤ (d:ℝ) := by exact_mod_cast hd
  unfold gap
  push_cast [Nat.cast_sub hd]
  linarith only [h]

theorem twice_count (hc : Balanced c d) (hd : 18 ≤ d)
    (hu : ∀ x y, x ≠ y → agreement c x y ≤ 2*d) :
    Fintype.card V * 8 * d * (d-18)^4 < 8^4 * 15^3 * totalCopies c :=
  cap_count hc (by omega) (by omega : 3 ≤ 2*d) hu (by decide : 0 < 8) (by
    simpa only [Nat.cast_ofNat] using gap_two hd)

#print axioms below_mean
#print axioms cap_count
#print axioms gap_two
#print axioms twice_count
end Bounds811.Octet
