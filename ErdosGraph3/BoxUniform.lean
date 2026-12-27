import ErdosGraph3.BoxBlock
import ErdosGraph3.BoxPower

/-!
# A quantitative comparison of neighbouring targets

For blocks of length B and B+1, perform 2B gain steps and
bound the entire error by ((B+2)² M)^(2B). A lower bound from
4B ordinary stages absorbs it once W is exponential in B.
-/

namespace Bounds609.Box
variable {B M W : ℕ} {X Y : ℕ → ℕ}

theorem linear_pow (s : ℕ) : s+1 ≤ 2^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ]
    omega

theorem Blocks.Pair.uniform (h : Blocks.Pair B M X Y) (hm : 0 < M) (q : ℕ) :
    ∀ u, 0 < u → (B+q)*Y u ≤ B*X u + ((B+2)^2*M)^q := by
  let E := (B+2)^2*M
  have hm' : (B+2)^2 ≤ E := Nat.le_mul_of_pos_right _ hm
  induction q with
  | zero =>
    intro u hu
    have := Nat.mul_le_mul_left B (h.base hu)
    simp only [add_zero,pow_zero]
    omega
  | succ q ih =>
    intro u hu
    have hs := h.gain q (E^q) ih hu
    refine hs.trans (Nat.add_le_add_left ?_ _)
    have hz : q+1 ≤ E^q := (linear_pow q).trans (Nat.pow_le_pow_left (by nlinarith) q)
    have ht : B+q+1 ≤ (B+1)*E^q*M := by
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ hm)
      exact le_trans (by nlinarith : B+q+1 ≤ (B+1)*(q+1)) (Nat.mul_le_mul_left _ hz)
    calc
      _ ≤ (B+1)*E^q*M + (B+1)*E^q*M :=
        Nat.add_le_add ht (Nat.mul_le_mul_left _ (Nat.sub_le M u))
      _ = 2*(B+1)*M*E^q := by ring
      _ ≤ (B+2)^2*M*E^q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))
      _ = _ := (pow_succ' E q).symm

theorem threshold (hb : 3 ≤ B) :
    (4*4^(4*B))^2*(B+2)^2 ≤ 2^(20*B) := by
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (linear_pow (B+1)) 2)) ?_
  rw [show 4*4^(4*B) = 2^(2*(4*B+1)) by rw [pow_mul 2 2 (4*B+1),pow_succ']; rfl]
  rw [← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Z_reserve (hb : 3 ≤ B) (hw : 2^(20*B) ≤ W)
    {m : ℕ} (hm : 0 < m) (hu : m ≤ 8*B^2) :
    ((B+2)^2*W)^(2*B) ≤ Z W m := by
  let D := 4^(4*B)
  let u := W / (2*D)
  have hd : 1 ≤ D := by unfold D; exact Nat.one_le_pow _ _ (by decide)
  have hr : (4*D)^2*(B+2)^2 ≤ W := (threshold hb).trans hw
  have ht : 4*D*(B+2)^2 ≤ u := by
    rw [show u = W / (2*D) by rfl,Nat.le_div_iff_mul_le (by omega)]
    refine le_trans ?_ hr
    nlinarith [Nat.zero_le (D^2*(B+2)^2)]
  have hm' : m ≤ u := by
    have hD : 2 ≤ D := (show 2 ≤ 4*B+1 by omega).trans
      ((linear_pow _).trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
    exact hu.trans (le_trans (by nlinarith [Nat.mul_le_mul_right ((B+2)^2) hD]) ht)
  have h₁ : W < (u+1)*(2*D) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self u)
  have h₂ : W ≤ 4*D*u := by
    nlinarith [Nat.mul_le_mul_left D (show 1 ≤ u by omega)]
  have hl : (B+2)^2*W ≤ u^2 := by
    linarith only [Nat.mul_le_mul_left ((B+2)^2) h₂,Nat.mul_le_mul_right u ht]
  have hk : D*(m+u) ≤ W := by
    refine le_trans ?_ (show u*(2*D) ≤ W from Nat.div_mul_le_self _ _)
    nlinarith
  refine (Nat.pow_le_pow_left hl (2*B)).trans ?_
  rw [← pow_mul,show 2*(2*B) = 4*B by omega]
  exact Z_power _ _ hm hk

#print axioms Blocks.Pair.uniform
#print axioms Z_reserve
end Bounds609.Box
