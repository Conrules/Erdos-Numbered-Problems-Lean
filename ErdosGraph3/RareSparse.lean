import ErdosGraph3.RareJoin

/-!
# The case of few partners

The local moment bound has an additive term linear in F. In the
non-greedy range F already exceeds 6d. Thus both the additive term
and the term depending on β fit within the neighbourhood budget.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β γ : ℝ}

lemma Phase.sparse_limit (h : Phase N r q β d)
    (cost : SparseCost N q γ d) (lg : (N:ℝ) ≤ q*F) (cap : (F:ℝ)*D^2 ≤ 32*γ + 2*F) : 3*d*D ≤ F := by
  have fp := pos_of_mul_pos_right (h.xp.trans_le lg) h.qp.le
  have f := (h.neighbourhood fp (h.short.trans lg)).2
  have wide : 6*(d:ℝ) ≤ F := by
    linarith only [f,h.upper,h.pow_le (by decide : 53 < 73),pow_pos h.rp 53]
  have u : 1024*(d:ℝ)^2*γ ≤ (F:ℝ)^3 := by
    apply le_of_mul_le_mul_right _ (pow_pos h.qp 3)
    unfold SparseCost at cost
    linarith only [cost,pow_le_pow_left₀ h.xp.le lg 3]
  have a : 3*(d:ℝ)*D ≤ F := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) fp.le
    apply le_of_mul_le_mul_left _ fp
    have e := pow_le_pow_left₀ (show 0 ≤ 6*(d:ℝ) by positivity) wide 2
    linarith only [u,mul_le_mul_of_nonneg_left cap (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_right e fp.le,pow_pos fp 3]
  exact_mod_cast a

theorem Phase.sparse (h : Phase N r q β d) (gp : 0 < γ) (cost : SparseCost N q γ d)
    (ay : A ⊆ Y)
    (low : Degenerate H T d) (fx : deg G A x = F)
    (lg : (N:ℝ) ≤ q*F) (light : (weight G Y x:ℝ) ≤ 8*γ) (sz : 3072*#T ≤ F) :
    Fits H G T A := by
  let _ : Nonempty V := ⟨x⟩
  have fp : 0 < F := by exact_mod_cast pos_of_mul_pos_right (h.xp.trans_le lg) h.qp.le
  obtain ⟨B,sub,b,k,c,g⟩ := cut ((show near G A x ⊆ A from near_subset).trans ay)
    (fun _ hy => (mem_near.mp hy).2) fx fp gp light
  have lim := h.sparse_limit cost lg c
  exact (greedy low g (by linarith only [lim,sz,b])).mono (sub.trans near_subset)

#print axioms Phase.sparse_limit
#print axioms Phase.sparse
end Bounds567.Packing.Rare
