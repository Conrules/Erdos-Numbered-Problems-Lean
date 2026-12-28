import ErdosGraph3.BridgeExceptional

/-!
# Size and degree after the second restriction

The centre has red degree A at least F/2 and 3dF exceeds N. After
two halvings at least A/4 sites remain. This gives the LocalScale input
for any p with p² ≥ 4d.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}

lemma twice_scale {p : ℝ} {u l b : ℕ}
    (far : N < 3*d*F) (high : F ≤ 2*u) (vol : u*l^2 ≤ 24*N)
    (half : u ≤ 4*b) (pp : 0 < p) (big : 4*(d:ℝ) ≤ p^2) :
    (N:ℝ) ≤ 6*p^2*b ∧ (l:ℝ) ≤ 6*p := by
  have a : N < 6*d*u := by linarith only [far,Nat.mul_le_mul_left d high]
  have pos : 0 < u := Nat.pos_of_ne_zero fun e => by simp [e] at a
  have q : N ≤ 24*d*b := by linarith only [a,Nat.mul_le_mul_left d half]
  have t : l^2 ≤ 144*d := by
    apply le_of_mul_le_mul_left _ pos
    linarith only [a,vol]
  constructor
  · have c : (N:ℝ) ≤ 24*d*b := by exact_mod_cast q
    linarith only [c,mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α := ℝ) b)]
  have e : (l:ℝ)^2 ≤ 144*d := by exact_mod_cast t
  nlinarith only [pp,big,e]

lemma centre_out [Fintype V] (pos : 0 < N) (lx : load G x ≤ 8*N)
    (i : I ⊆ near G S x) (zi : ∀ y ∈ I, G.Adj z y) (lg : 12*N < (#I)^2) :
    z ∉ near G S x := by
  intro hz
  have e := narrow_adjacent pos lx (fun _ h => (mem_near.mp h).2) hz
  have part : I ⊆ near G (near G S x) z := fun y hy => mem_near.mpr ⟨i hy,zi y hy⟩
  exact lg.not_ge ((Nat.pow_le_pow_left (card_le_card part) 2).trans e)

#print axioms twice_scale
#print axioms centre_out
end Bounds567.Packing
