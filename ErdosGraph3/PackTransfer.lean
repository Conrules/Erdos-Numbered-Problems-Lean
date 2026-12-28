import ErdosGraph3.PackWindow

/-!
# Transferring a maximum-degree estimate to a Ramsey bound

For a K₄,₄-free red graph we need a set of at least half the vertices on
which red degrees are at most 4N/p. The target degeneracy may then reach
p log N / 30720, provided the large-order density conditions hold.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {B : Finset V}
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
  {p r : ℝ} {N D d : ℕ}

omit [DecidableRel H.Adj] in
lemma direct (pos : 0 < N) (eq : Fintype.card V = N)
    (ord : 6 * Fintype.card W ≤ N) (sz : N ≤ 2 * #B) (red : ∀ v ∈ B, deg G B v ≤ D)
    (cap : p*D ≤ 4*N) (low : Degenerate H univ d) (easy : 16*(d:ℝ) ≤ p) :
    H ⊑ Gᶜ := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by rwa [eq])
  have cost : 4*d*D ≤ N := by
    have h : 4*(d:ℝ)*D ≤ N := by
      linarith only [cap,mul_le_mul_of_nonneg_right easy (Nat.cast_nonneg (α := ℝ) D)]
    exact_mod_cast h
  have room : #(univ : Finset W) + d*D ≤ #B := by
    rw [card_univ]
    linarith
  exact (greedy low red room).copy

lemma transfer_large (eq : Fintype.card V = N) (win : Window N p r)
    (ord : 6 * Fintype.card W ≤ N) (edges : 12 * #H.edgeFinset ≤ N)
    (sz : N ≤ 2 * #B) (red : ∀ v ∈ B, deg G B v ≤ D)
    (cap : p*D ≤ 4*N) (res : Restricted G 4 3) (low : Degenerate H univ d)
    (hd : 256*(d:ℝ) ≤ p * log r) : H ⊑ Gᶜ := by
  have pp := win.pp
  have rp := win.rp
  have np := win.xp
  have b : (N:ℝ) ≤ 2*(#B:ℝ) := by exact_mod_cast sz
  have upper : (#B:ℝ) ≤ N := by exact_mod_cast (card_le_univ B).trans_eq eq
  have bound (v : V) (hv : v ∈ B) : (deg G B v:ℝ) ≤ 4*N/p := by
    refine (Nat.cast_le.mpr (red v hv)).trans ?_
    rw [le_div_iff₀ pp,mul_comm]
    exact cap
  have host := res.host rfl (by linarith) upper (by positivity) bound
    (win.spread b) win.fourth
  apply core_extend sz ord red
  apply pack_range (win.range hd) host upper _ (win.walks b) _ (low.restrict (subset_univ _))
  · rw [mul_div_cancel₀ _ pp.ne']
    linarith
  · have small : 2 * #(core H N D) ≤ D := by
      apply le_of_mul_le_mul_right _ (show 0 < N by exact_mod_cast np)
      linarith only [core_volume H N D,Nat.mul_le_mul_left D edges]
    have a : 2 * (#(core H N D):ℝ) ≤ D := by exact_mod_cast small
    have v : 16*r ≤ p := by nlinarith [win.lim,win.one]
    have e : 16*r*D ≤ 4*N :=
      (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg D)).trans cap
    linarith only [b,e,mul_le_mul_of_nonneg_left a rp.le]

theorem transfer (eq : Fintype.card V = N) (pos : 0 < N) (pp : 0 < p)
    (ord : 6 * Fintype.card W ≤ N) (edges : 12 * #H.edgeFinset ≤ N)
    (sz : N ≤ 2 * #B) (red : ∀ v ∈ B, p*(deg G B v:ℝ) ≤ 4*N) (res : Restricted G 4 3)
    (low : Degenerate H univ d) (hd : 30720*(d:ℝ) ≤ p * log N)
    (bounds : ∀ r : ℝ, 65536 ≤ r → (N:ℝ) = r^120 → r^40 ≤ p ∧ p ≤ r^48) :
    H ⊑ Gᶜ := by
  obtain ⟨v,hv,hi⟩ := exists_max_image B (deg G B) (card_pos.mp (by omega))
  obtain ⟨r,one,hN,_,_⟩ := root_window (X := N) (by exact_mod_cast show 1 ≤ N from pos)
  rw [hN,log_pow] at hd
  norm_num at hd
  have small : 256*(d:ℝ) ≤ p * log r := by linarith
  rcases le_total r 65536 with le | ge
  · exact direct pos eq ord sz hi (red v hv) low (window_small one le pp small)
  obtain ⟨a,c⟩ := bounds r ge hN
  exact transfer_large eq ⟨hN,ge,a,c⟩ ord edges sz hi (red v hv) res low small

#print axioms transfer_large
#print axioms transfer
end Bounds567.Packing
