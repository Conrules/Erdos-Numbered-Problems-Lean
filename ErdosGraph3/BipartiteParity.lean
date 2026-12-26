import ErdosGraph3.BipartiteEliminate

/-!
# Parity in the low class

When the residual matrix vanishes, any low row of shortfalls
is the low-class indicator. The sum of codegrees over adjacent
vertices is even. Applying this at a low vertex, and using
the same parity at a full-degree vertex, forces b = 0.
-/

noncomputable section
namespace Bounds558.Extremal
open SimpleGraph Finset Matrix
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m t : ℕ} {S T : Finset V} {x y z : V}
variable {H : Finset V} {b : ℕ}

theorem Frame.no_extra (h : Frame G m t b H) (z : rem G m t = 0) : b = 0 := by
  have pos : 0 < #Hᶜ := by
    have a := h.card_low
    have := h.pos
    have := h.extra
    unfold top at a
    omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have n := mem_compl.mp hx
  have d : drop G m t x = 1 := by rw [h.drop_eq,if_neg n]
  have l (y : V) : lack G m t x y = drop G m t y := by
    have a : rem G m t x y = 0 := by rw [z,Matrix.zero_apply]
    rw [rem,Matrix.of_apply,d,Nat.cast_one,one_mul,sub_eq_zero,Nat.cast_inj] at a
    exact a
  have v : ∑ y ∈ G.neighborFinset x, lack G m t x y = hit G Hᶜ x := by
    simp_rw [l,h.drop_eq,mark_count]
  have a := h.walk x x
  have u := h.equitable x
  rw [v,h.low_degree n,if_neg (G.loopless.irrefl x),add_zero] at a
  rw [d,mul_one] at u
  obtain ⟨i,r⟩ := local_even G x
  obtain ⟨j,s⟩ := h.even
  have p : 2*i + 2*t = 2*j + b := by
    unfold top at s
    linarith only [r,s,u,a]
  have := h.extra
  omega

#print axioms Frame.no_extra
end Bounds558.Extremal
