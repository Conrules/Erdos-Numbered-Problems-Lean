import ErdosGraph3.RareIterCore

/-!
# A second threshold for small partner sets

When a vertex has many partners the two-order embedding works
as before. Otherwise the local core argument applies. Its input
is precisely the new squared log log r allowance in IterCost.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d e : ℕ}
  {X r p L q β u γ : ℝ}

variable [Fintype V] [Fintype W] [DecidableRel H.Adj]

theorem Phase.iter_fit (h : Phase N r q β d) (k : Phase N r u γ e)
    (big : 1024 ≤ log r) (cost : IterCost N r q γ d) (eq : Fintype.card V = N)
    (pos : 0 < N) (no : ¬H5 ⊑ G) (loads : ∀ y ∈ A, load G y ≤ 8*N)
    (edges : 73728*#H.edgeFinset ≤ N) (split : SplitOrder H T (r^64) d e)
    (low : Degenerate H T d) (sz : N ≤ 8*#A)
    (hx : x ∈ A) (red : ∀ y ∈ A, deg G A y ≤ deg G A x)
    (alt : γ ≤ #(partners G A x) ∨ ∃ Y, A ⊆ Y ∧ (weight G Y x:ℝ) ≤ 8*γ)
    (core : 3072*#T ≤ deg G A x) : Fits H G T A := by
  let F := deg G A x
  rcases le_total (q*F) (N:ℝ) with thin | thick
  · have u : (N:ℝ) ≤ 8*#A := by exact_mod_cast sz
    have a : r^120 ≤ (#A:ℝ) := by linarith only [h.upper_order,u]
    have t : (#T:ℝ) ≤ r^80 := (show (#T:ℝ) ≤ F by
      exact_mod_cast (show #T ≤ deg G A x by omega)).trans (h.first_limit (Nat.cast_nonneg _) thin)
    by_cases fp : 0 < F
    · exact h.first pos loads a fp red (thin.trans u) thin t low
    exact h.zero a (fun y hy => (red y hy).trans (Nat.eq_zero_of_not_pos fp).le) t low
  rcases alt with many|⟨Y,ay,light⟩
  · exact h.join_split k eq pos no loads split hx rfl thick many core
  have fp : 0 < F := by exact_mod_cast pos_of_mul_pos_right (h.xp.trans_le thick) h.qp.le
  obtain ⟨B,sub,b,D,c,g⟩ := cut ((show near G A x ⊆ A from near_subset).trans ay)
    (fun _ hy => (mem_near.mp hy).2) rfl fp k.bp light
  exact (h.interior big eq no (x := x) (fun _ hy => (mem_near.mp (sub hy)).2)
    edges low thick b core g (h.inner_degree thick k.short c)
    (h.iter_degree big cost thick c)).mono (sub.trans near_subset)

theorem Phase.iter_apply (h : Phase N r q β d) (k : Phase N r u γ e)
    (big : 1024 ≤ log r) (cost : IterCost N r q γ d)
    (eq : Fintype.card V = N) (pos : 0 < N)
    (active : ∀ x, ∃ y, H.Adj x y) (edges : 73728*#H.edgeFinset ≤ N)
    (low : Degenerate H univ d) (split : SplitOrder H univ (r^64) d e) :
    H5 ⊑ G ∨ H ⊑ Gᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨A,sz,loads,x,hx,red,alt⟩ := partition eq pos no k.bp
  have large : 8 ≤ N := by
    have v : (8:ℝ) ≤ N := by linarith only [h.upper_order,one_le_pow₀ h.one (n := 120)]
    exact_mod_cast v
  have vp : 0 < N/4 := by omega
  have count := size_no_isolates H active
  apply core_extend (by omega : N/4 ≤ 2*#A) (by omega : 6 * Fintype.card W ≤ N/4) red
  apply h.iter_fit k big cost eq pos no loads edges (split.restrict (subset_univ _))
    (low.restrict (subset_univ _)) sz hx red alt
  have a : 18432*#H.edgeFinset ≤ N/4 := by omega
  apply le_of_mul_le_mul_right _ vp
  linarith only [core_volume H (N/4) (deg G A x),Nat.mul_le_mul_left (deg G A x) a]

#print axioms Phase.iter_fit
#print axioms Phase.iter_apply
end Bounds567.Packing.Rare
