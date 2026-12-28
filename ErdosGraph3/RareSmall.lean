import ErdosGraph3.RareInside

/-!
# A complete embedding inside the partner set

This statement requires no edge bound on the exceptional subgraph. Its
order and degeneracy suffice. Restricting the load count to Y is
important even though the global load bound also remains available.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

theorem Phase.small (h : Phase N r q β d) (eq : Fintype.card V = N)
    (pos : 0 < N) (no : ¬H5 ⊑ G) (loads : ∀ y ∈ Y, load G y ≤ 8*N)
    (ybig : β ≤ (#Y:ℝ)) (order : (#T:ℝ) ≤ r^64) (low : Degenerate H T d) :
    Fits H G T Y := by
  have yp := h.bp.trans_le ybig
  have yx : (#Y:ℝ) ≤ N := by exact_mod_cast (card_le_univ Y).trans_eq eq
  have total : (∑ x ∈ Y, weight G Y x : ℕ) ≤ 4*(#Y:ℝ)*(#Y:ℝ) := by
    have e : (∑ x ∈ Y, weight G Y x : ℕ) ≤ 2*(#Y:ℝ)^2 := by exact_mod_cast weight_total no Y
    linarith only [e,sq_nonneg (#Y:ℝ)]
  obtain ⟨A,sub,a,c,x,hx,red⟩ := select_set (by exact_mod_cast yp) yp total
  have sa : (#Y:ℝ) ≤ 2*(#A:ℝ) := by exact_mod_cast a
  have sz : r^120 ≤ (#A:ℝ) := by linarith only [h.enough,ybig,sa]
  have t : (#T:ℝ) ≤ r^80 := order.trans (pow_le_pow_right₀ h.one (by decide))
  let F := deg G A x
  rcases le_total (q*F) (#Y:ℝ) with thin | dense
  · apply Fits.mono _ sub
    by_cases fp : 0 < F
    · exact h.first pos (fun y hy => loads y (sub hy)) sz fp red
        (by linarith only [sa,thin,yp]) (thin.trans yx) t low
    exact h.zero sz (fun y hy => (red y hy).trans (Nat.eq_zero_of_not_pos fp).le) t low
  exact h.inside eq no ybig sub (c _ hx) rfl dense order low

#print axioms Phase.small
end Bounds567.Packing.Rare
