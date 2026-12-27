import ErdosGraph3.OddPolar

/-!
# Mixed diagonal terms in the tensor expansion

At a fixed vertex the two sets of factors are measured by their
compressed product. The norm bound for the mixed product only
needs to hold between the two copies of the projection.
-/

namespace Bounds609
open Finset Matrix

theorem Bnd.form {J : Type*} [Fintype J] {A : Matrix J J ℝ} {d : ℝ}
    (h : Bnd A (d^2)) (hd : 0 ≤ d) (x : J → ℝ) :
    |x ⬝ᵥ (A *ᵥ x)| ≤ d * (x ⬝ᵥ x) := by
  rcases hd.eq_or_lt with he|he
  · have hu := h x
    rw [← he,zero_pow (by decide : 2 ≠ 0),zero_mul] at hu
    have hz := dotProduct_self_eq_zero.mp (le_antisymm hu (dot_self_nonneg _))
    simp [hz,← he]
  · refine (abs_dot_le x (A *ᵥ x) he).trans ?_
    have hv : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) / d ≤ d * (x ⬝ᵥ x) := by
      rw [div_le_iff₀ he]
      linarith [h x]
    linarith

variable {ι I V : Type*} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I]
  (P : ι → V → Matrix I I ℝ) (hPs : ∀ i x, (P i x)ᵀ = P i x)
  (hPi : ∀ i x, P i x * P i x = P i x)
  (α β : ι → V → Matrix I I ℝ) (d : ι → V → ℝ)

abbrev piece (S : Finset ι) (x : V) (w : (ι → I) → ℝ) :=
  Qs P S x *ᵥ (As α S x *ᵥ w)

variable [Fintype V] [DecidableEq V]
include hPs hPi

theorem mixed_diagonal (hd : ∀ i x, 0 ≤ d i x)
    (hab : ∀ i x, Bnd (P i x * (α i x)ᵀ * β i x * P i x) ((d i x)^2))
    (S : Finset ι) (x : V) (w : (ι → I) → ℝ) (hw : Pk P x *ᵥ w = w) :
    |piece P α S x w ⬝ᵥ piece P β S x w| ≤ (∏ i ∈ S, d i x) * (w ⬝ᵥ w) := by
  let M := fun i => if i ∈ S then P i x * (α i x)ᵀ * β i x * P i x else P i x * P i x
  have hk : Bnd (kron M) ((∏ i ∈ S, d i x)^2) := by
    rw [← Finset.prod_pow,← Finset.prod_ite_mem_eq]
    apply bnd_kron
    · exact fun i hi => absurd (mem_univ i) hi
    · intro i _
      by_cases hi : i ∈ S
      · simpa [M,hi] using hab i x
      · simpa [M,hi,hPi] using bnd_proj (hPs i x) (hPi i x)
    · intro i _
      split <;> positivity
  have h := hk.form (prod_nonneg fun i _ => hd i x) w
  unfold M at h
  rw [Lf_term P hPs hPi α β S x x,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose] at h
  simp only [← mulVec_mulVec,hw] at h
  exact h

theorem piece_fixed (S : Finset ι) (x : V) (w : (ι → I) → ℝ) :
    Qs P S x *ᵥ piece P α S x w = piece P α S x w := by
  rw [piece,mulVec_mulVec,Qs_idem P hPs hPi]

#print axioms mixed_diagonal
end Bounds609
