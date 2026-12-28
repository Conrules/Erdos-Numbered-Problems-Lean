import ErdosGraph3.RareEntropy

/-!
# A first-stage copy in a low-degree set

The clipped theorem only needs a codegree bound along edges. The load of
all retained vertices in the original red graph supplies that bound on
every subsequent subset.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

lemma Phase.first (h : Phase N r q β d) (pos : 0 < N)
    (loads : ∀ y ∈ S, load G y ≤ 8*N) (sz : r^120 ≤ (#S:ℝ))
    (dp : 0 < D) (red : ∀ y ∈ S, deg G S y ≤ D)
    (cap : q*D ≤ 8*(#S:ℝ)) (upper : q*D ≤ N)
    (order : (#T:ℝ) ≤ r^80) (low : Degenerate H T d) :
    Fits H G T S := by
  have rp := h.rp
  have np := (pow_pos rp 120).trans_le sz
  have pd : (0:ℝ) < D := by exact_mod_cast dp
  have board : Clipped.Board G S #S D (4*r^64) := by
    apply Clipped.board_of_edge rfl np pd (by positivity) (fun y hy => Nat.cast_le.mpr (red y hy))
    intro z hz i hi
    have a := narrow_adjacent pos (loads z hz) (U := near G S z)
      (fun _ hy => (mem_near.mp hy).2) hi
    have e : (deg G (near G S z) i:ℝ)^2 ≤ 12*N := by exact_mod_cast a
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    linarith only [e,h.size,h.xp]
  exact Clipped.pack_clipped board (h.entropy_margin sz pd cap upper order) low le_rfl

omit [Fintype V] in
lemma Phase.zero (h : Phase N r q β d) (sz : r^120 ≤ (#S:ℝ))
    (red : ∀ y ∈ S, deg G S y ≤ 0) (order : (#T:ℝ) ≤ r^80) (low : Degenerate H T d) :
    Fits H G T S := by
  have cap : (#T:ℝ) ≤ #S :=
    order.trans ((pow_le_pow_right₀ h.one (by decide : 80 ≤ 120)).trans sz)
  obtain ⟨x,_⟩ := card_pos.mp (by exact_mod_cast (pow_pos h.rp 120).trans_le sz : 0 < #S)
  let _ : Nonempty V := ⟨x⟩
  exact greedy low red (by rw [mul_zero,add_zero]; exact_mod_cast cap)

#print axioms Phase.first
#print axioms Phase.zero
end Bounds567.Packing.Rare
