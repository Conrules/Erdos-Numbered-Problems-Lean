import ErdosGraph3.BridgeEither

/-!
# A packing criterion without a maximum-degree hypothesis

Choose a low-load set. If regularization is too expensive, the large
red degree already pays for a greedy embedding. Otherwise the pair
dichotomy handles a core when direct greedy embedding does not apply.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}
variable [Fintype V] [Fintype W] {q p r L k : ℝ}

theorem erdos_567_h5_route (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 36864 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (a : Route N q p r L k d) : H5 ⊑ G ∨ H ⊑ Gᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  let _ : Nonempty V := Fintype.card_pos_iff.mp (eq.symm ▸ pos)
  have sz := size_no_isolates H active
  have order : 6 * Fintype.card W ≤ N := by omega
  obtain ⟨U,szU,loads,x,hx,red⟩ := cut_load eq pos no
  let D := deg G U x
  by_cases price : 8*q*(D:ℝ) ≤ N
  · obtain ⟨S,sub,s,F,sup,B,i,many,ct⟩ := regularize a.outer.pp szU red price
    by_cases easy : 3*d*F ≤ N
    · have room : #(@univ W _) + d*F ≤ #S := by rw [card_univ]; linarith
      exact (greedy low sup room).copy
    exact core_extend s order sup (a.either eq pos no edges low (lt_of_not_ge easy)
      sup i many ct (fun y hy => loads y (sub hy)))
  have e : (N:ℝ) ≤ 8*q*D := le_of_not_ge price
  have dp : (0:ℝ) < D :=
    pos_of_mul_pos_right (a.inner.xp.trans_le e) (by have := a.outer.pp; positivity)
  have big : 216*d^2*N ≤ D^3 := by exact_mod_cast a.first D dp.le e
  exact core_extend (by omega : N ≤ 2*#U) order red
    (large_greedy eq pos edges low (loads _ hx) rfl (by exact_mod_cast dp) big)

#print axioms erdos_567_h5_route
end Bounds567.Packing
