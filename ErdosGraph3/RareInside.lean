import ErdosGraph3.RareSecond

/-!
# Fitting the exceptional vertices in the dense-degree case

Within the partner set alone, pass to the neighbours of a vertex of
large degree. A local count in the partner set pays for this move. The
red codegree inside a single neighbourhood is at most one.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

lemma Phase.inside (h : Phase N r q β d) (eq : Fintype.card V = N)
    (no : ¬H5 ⊑ G) (ybig : β ≤ (#Y:ℝ)) (ay : A ⊆ Y)
    (lx : (weight G Y x:ℝ) ≤ 8*(#Y:ℝ)) (fx : deg G A x = F)
    (lg : (#Y:ℝ) ≤ q*F) (order : (#T:ℝ) ≤ r^64) (low : Degenerate H T d) :
    Fits H G T Y := by
  have yp := h.bp.trans_le ybig
  have qp := h.qp
  have fp := pos_of_mul_pos_right (yp.trans_le lg) qp.le
  have fy : (F:ℝ) ≤ #Y := Nat.cast_le.mpr
    (fx ▸ card_le_card ((show near G A x ⊆ A from near_subset).trans ay))
  obtain ⟨B,sub,b,k,vol,red⟩ := cut ((show near G A x ⊆ A from near_subset).trans ay)
    (fun _ hy => (mem_near.mp hy).2) fx (by exact_mod_cast fp) yp lx
  have fb : (F:ℝ) ≤ 2*(#B:ℝ) := by exact_mod_cast b
  have bn : (0:ℝ) < #B := by linarith
  have hi := ybig.trans lg
  have limit := h.local_limit fp hi (L := k) (by linarith only [vol,fy,lg])
  have bounds := h.allowance (n := #B) (by linarith only [fb,(h.neighbourhood fp hi).2,bn])
  have sup (v : V) (hv : v ∈ B) : (deg G B v:ℝ) ≤ 6*F/q := by
    refine (Nat.cast_le.mpr (red _ hv)).trans ?_
    rw [le_div_iff₀ qp,mul_comm]
    exact limit
  apply Fits.mono (B := B) _ (sub.trans (near_subset.trans ay))
  apply pack_pairs h.range rfl bn _ (by positivity) sup _ bounds.1
    (k := 1) zero_le_one bounds.2.1 _ _ low
  · exact_mod_cast (card_le_univ B).trans_eq eq
  · rw [show q/4 * (6*F/q) = 6*(F:ℝ)/4 by field_simp]
    linarith only [fb,bn]
  · intro v hv z hz ne
    exact_mod_cast red_pair_inside no (p := x) (S := B)
      (fun _ hu => (mem_near.mp (sub hu)).2) v hv z hz ne
  linarith only [bounds.2.2,mul_le_mul_of_nonneg_right order h.rp.le]

#print axioms Phase.inside
end Bounds567.Packing.Rare
