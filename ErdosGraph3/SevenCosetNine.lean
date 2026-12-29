import ErdosGraph3.SevenCosetTwo

/-!
# Matching upper and lower coefficients along n=2q²

For every power q=2^s with s positive we have two separate
hosts on 2q² vertices, each with at least 2q³−q edges. The
first avoids K₂,₃ and the second avoids Q₃−v. Combined with
the bipartite classification this applies to every eligible
fixed seven-vertex pattern, including disconnected patterns.
-/

noncomputable section
namespace Bounds766.CosetGraph
open Finset SimpleGraph Bounds766.Squares Bounds766.Seven
open scoped Classical

open scoped ENat
variable {q n : ℕ}

lemma power_quarter (p : 2 ≤ q) : 2*q^3-q ≤ (2*q^2)^2/4 := by
  have h : 2*q^3 ≤ q^4 := by
    rw [pow_succ' q 3]
    exact Nat.mul_le_mul_right _ p
  rw [show (2*q^2)^2 = 4*q^4 by ring]
  omega

theorem two_fields {F K : Type*} [Field F] [Field K] [Fintype F] [Fintype K]
    [CharP F 2] [CharP K 2] (p : 2 ≤ q) (u : Fintype.card F = q)
    (v : Fintype.card K = 2*q) :
    ((2*q^3-q : ℕ) : ℕ∞) ≤ minExtremalNumber (2*q^2) 7 9 := by
  obtain ⟨G,h,t⟩ := sparse_power v
  exact fixed_nine_lower (power_quarter p) h (Fintype.card_fin _).le
    (Nat.sub_le_iff_le_add.mpr t) (Nat.sub_le_iff_le_add.mpr (corner_power u))

theorem erdos_766_nine_binary {s : ℕ} (ps : 0 < s) (hs : 2^s = q) :
    2*q^3 ≤ (minExtremalNumber (2*q^2) 7 9).toNat + q := by
  let F := GaloisField 2 s
  let K := GaloisField 2 (s+1)
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype K := Fintype.ofFinite K
  have u : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 s ps.ne']
    exact hs
  have v : Fintype.card K = 2*q := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 (s+1) (by omega),pow_succ',hs]
  have t : 2 ≤ q := hs ▸ Nat.le_self_pow ps.ne' 2
  have h := two_fields t u v
  obtain ⟨H,_,e⟩ := minimum (2*q^2) (k := 7) (l := 9) (by decide)
  have z : 2*q^3-q ≤ extremalNumber (2*q^2) H := by exact_mod_cast h.trans e.ge
  rw [← e,ENat.toNat_natCast]
  omega

lemma normalize_power (q : ℕ) :
    Real.sqrt 2/2*(↑(2*q^2 : ℕ):ℝ)*Real.sqrt (2*q^2 : ℕ) = 2*(q:ℝ)^3 := by
  push_cast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_sq (by positivity)]
  linear_combination ((q:ℝ)^3)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem binary_sharp {s : ℕ} (ps : 0 < s) (hs : 2^s = q) (e : n = 2*q^2) :
    Real.sqrt 2/2*n*Real.sqrt n ≤ ((minExtremalNumber n 7 9).toNat:ℝ) + q ∧
    ((minExtremalNumber n 7 9).toNat:ℝ) ≤
      Real.sqrt 2/2*n*Real.sqrt n + (Real.sqrt (Real.sqrt n)+9/2)*n := by
  refine ⟨?_,nine_upper n⟩
  rw [e,normalize_power]
  exact_mod_cast erdos_766_nine_binary ps hs

#print axioms two_fields
#print axioms erdos_766_nine_binary
#print axioms binary_sharp
end Bounds766.CosetGraph
