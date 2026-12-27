import ErdosGraph3.BoxPower
import ErdosGraph3.BoxBlock

/-!
# Scaling the target of the ordinary splitting process

For fixed B ≥ 1 and every fixed A, the ratio Z(W,1)/Z(M,1)
eventually exceeds A whenever W/M ≥ (B+1)/B. The proof uses
only integer inequalities, with a polynomial error that can be
absorbed by the cost of the longer process.
-/

namespace Bounds609.Box

theorem rapid {B : ℕ} (hb : 0 < B) (A : ℕ) :
    ∃ N : ℕ, ∀ W M : ℕ, N ≤ W → 0 < M → (B+1)*M ≤ B*W →
      A*Z M 1 ≤ Z W 1 := by
  let L := 3*B-1
  let q := (B+1)*(A*2^L)
  obtain ⟨C,hC⟩ := Blocks.gains B q
  obtain ⟨N,hN⟩ := Z_large C q
  refine ⟨N,?_⟩
  intro W M hw hm hs
  have h := hC M _ _ hm (Blocks.original hb hs) 1 (by decide)
  have hl : 1+L = B*(1+2) := by unfold L; omega
  have hj : Z M 1 ≤ 2^L * Z M (B*(1+2)) := hl ▸ Z_head M L
  have he : M ≤ W := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right M (Nat.le_succ B)).trans hs) hb
  have hz := (Nat.mul_le_mul_left C (Nat.pow_le_pow_left he q)).trans (hN _ hw)
  have hu := Z_anti W (show 0 < 1 by decide) (show 1 ≤ (B+1)*1 by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos B)
  calc
    _ ≤ (B+1)*(A*(2^L * Z M (B*(1+2)))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hj)
    _ = q*Z M (B*(1+2)) := by unfold q; ring
    _ ≤ (B+q)*Z M (B*(1+2)) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ B*Z W ((B+1)*1) + C*M^q := h
    _ ≤ (B+1)*Z W 1 := by linarith only [hz,Nat.mul_le_mul_left B hu]

theorem relative (t A : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ M : ℕ, 0 < M ∧ M ≤ n ∧
      (t+3)*(n-2*M) ≤ n ∧ A*n*Z M 1 ≤ Z n 1 := by
  let B := 16*(t+3)
  have hb : 0 < B := by unfold B; omega
  obtain ⟨N,hN⟩ := rapid hb (A*(2*B))
  refine ⟨4*N+B+16,?_⟩
  intro n hn
  let H := n / B
  let M := n/2-2*H
  let W := n/2-H
  have hH : 1 ≤ H := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hn₁ : B*H ≤ n := Nat.mul_div_le _ _
  have hn₂ : n < (H+1)*B := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self H)
  have hb' : 16 ≤ B := by unfold B; omega
  have hu : 16*H ≤ n := le_trans (Nat.mul_le_mul_right H hb') hn₁
  have hw : 0 < M := by unfold M; omega
  have hn₃ : n ≤ 2*B*H := by nlinarith
  have ha : M + H = W := by unfold M W; omega
  have hle : (B+1)*M ≤ B*W := by
    rw [← ha,mul_add,add_mul,one_mul]
    have hm : n ≤ 2*(B*H) := by rw [← mul_assoc]; exact hn₃
    unfold M
    omega
  have hl : 2*W+H ≤ n := by unfold W; omega
  have h₁ := hN W M (by unfold W; omega) hw hle
  have h₂ := Z_scale hl (by decide : 0 < 1) (by omega)
  refine ⟨M,hw,by omega,?_,?_⟩
  · have hgap : n-2*M ≤ 5*H := by unfold M; omega
    refine (Nat.mul_le_mul_left _ hgap).trans (le_trans ?_ hn₁)
    unfold B
    nlinarith
  · refine le_trans ?_ h₂
    refine le_trans ?_ (Nat.mul_le_mul_left H h₁)
    linarith only [Nat.mul_le_mul_right (Z M 1) (Nat.mul_le_mul_left A hn₃)]

#print axioms rapid
#print axioms relative
end Bounds609.Box
