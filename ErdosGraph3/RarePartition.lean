import ErdosGraph3.RareSparse

/-!
# A centre for one of the two constructions

Select the centre only after fixing the set for the final extension.
Its degree in that set controls the order of the core. A single large
set with low global loads provides both alternatives.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A B U I S Y : Finset V} {T E : Finset W} {x y z : V} {N F D d : ℕ}
  {X r p L q β : ℝ}
variable [Fintype V]

theorem partition (eq : Fintype.card V = N) (pos : 0 < N)
    (no : ¬ H5 ⊑ G) (bp : 0 < β) :
    ∃ A : Finset V, N ≤ 8*#A ∧ (∀ y ∈ A, load G y ≤ 8*N) ∧
      ∃ x ∈ A, (∀ y ∈ A, deg G A y ≤ deg G A x) ∧
        (β ≤ #(partners G A x) ∨ ∃ Y, A ⊆ Y ∧ (weight G Y x:ℝ) ≤ 8*β) := by
  obtain ⟨U,sz,l,_⟩ := cut_load eq pos no
  rcases split_partners G U β with ⟨A,s,a,p⟩ | ⟨Y,s,y,p⟩
  · obtain ⟨x,hx,r⟩ := exists_max_image A (deg G A) (card_pos.mp (by omega))
    exact ⟨A,by omega,fun v hv => l _ (s hv),x,hx,r,Or.inl (p _ hx)⟩
  have t : (∑ x ∈ Y, weight G Y x : ℕ) ≤ 4*β*(#Y:ℝ) := by
    have e : ((∑ x ∈ Y, weight G Y x : ℕ):ℝ) ≤ 2*pairs G Y := by exact_mod_cast by_tips no Y
    linarith only [p,e]
  obtain ⟨A,a,b,c,x,hx,r⟩ := select_set (by omega) bp t
  exact ⟨A,by omega,fun v hv => l _ (s (a hv)),x,hx,r,Or.inr ⟨Y,a,c _ hx⟩⟩

variable [Fintype W] [DecidableRel H.Adj]

theorem Phase.fit (h : Phase N r q β d) (eq : Fintype.card V = N)
    (pos : 0 < N) (no : ¬H5 ⊑ G) (loads : ∀ y ∈ A, load G y ≤ 8*N)
    (edges : 2*#H.edgeFinset ≤ N) (low : Degenerate H T d) (sz : N ≤ 8*#A)
    (hx : x ∈ A) (red : ∀ y ∈ A, deg G A y ≤ deg G A x)
    (alt : β ≤ #(partners G A x) ∨ ∃ Y, A ⊆ Y ∧ (weight G Y x:ℝ) ≤ 8*β)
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
  · exact h.join eq pos no loads edges low hx rfl thick many core
  exact h.sparse ay low rfl thick light core

#print axioms partition
#print axioms Phase.fit
end Bounds567.Packing.Rare
