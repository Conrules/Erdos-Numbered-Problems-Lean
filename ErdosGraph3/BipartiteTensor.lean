import ErdosGraph3.BipartiteMixed

/-!
# Tensor products and iteration

Take the sum of two symmetric tables on the product of their
row sets. Fixing a column in one factor reduces a prescribed
difference to one in the other factor. We always choose a
factor where the two rows differ.
-/

noncomputable section
namespace Bounds558
open Finset
open scoped Classical

variable {K I J : Type} [AddCommGroup K] [DecidableEq K]
  [Fintype I] [Fintype J] {H : I → I → K} {G : J → J → K} {r s : ℕ}

def tensor (H : I → I → K) (G : J → J → K) (x y : I × J) : K :=
  H x.1 y.1 + G x.2 y.2

theorem Table.tensor_bound (h : Table H r) (g : Table G s) {n : ℕ}
    (u : r * Fintype.card J = n) (v : s * Fintype.card I = n) :
    Table (tensor H G) n := by
  refine ⟨fun i j => by unfold tensor; rw [h.symm i.1,g.symm i.2],?_⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ ne b
  rw [card_filter,Fintype.sum_prod_type]
  simp only [tensor,add_sub_add_comm]
  by_cases e : i = i'
  · have m : j ≠ j' := fun a => ne (Prod.ext e a)
    refine le_trans (b := ∑ _ : I, s) (sum_le_sum fun x _ => ?_) ?_
    · simp only [e,sub_self,zero_add]
      exact (card_filter _ _).symm.le.trans (g.limit j j' m b)
    · simp [← v,Nat.mul_comm]
  · rw [sum_comm]
    refine le_trans (b := ∑ _ : J, r) (sum_le_sum fun y _ => ?_) ?_
    · simp_rw [← eq_sub_iff_add_eq]
      exact (card_filter _ _).symm.le.trans (h.limit i i' e _)
    · simp [← u,Nat.mul_comm]

variable [Fintype K] {p a b d N : ℕ}

theorem Design.tensor (h : Design K r) (g : Design K s) :
    Design K (r*s*Fintype.card K) := by
  obtain ⟨I,_,H,u,h⟩ := h
  obtain ⟨J,_,G,v,g⟩ := g
  refine ⟨I × J,_,_,?_,h.tensor_bound g ?_ ?_⟩
  · rw [Fintype.card_prod,u,v]
    ring
  · rw [v,mul_assoc]
  · rw [u]
    ring

theorem Design.repeat_right (h : Design K r) (g : Design K s) (d : ℕ) :
    Design K (r*(s*Fintype.card K)^d) := by
  induction d with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ,← mul_assoc,← mul_assoc]
    exact ih.tensor g

theorem product_bound (hp : p.Prime) (odd : 2 < p) (ha : a ≠ 0)
    (large : 3 < p^a) (b d : ℕ)
    (f : Forces (p^a) 2 (2*p^b*(2*p^a)^d+1) N) :
    2*p^b*(2*p^a)^d*(p^a)^2+1 ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  have h := mixed_design (b := b) odd ha
    (large.trans_le (Nat.pow_le_pow_right hp.pos (Nat.le_add_right a b)))
  have g := mixed_design (b := 0) odd ha (by simpa using large)
  rw [pow_zero,mul_one] at g
  have w := h.repeat_right g d
  rw [vec_size] at w
  exact w.bound (vec_size p a) f

theorem five_twenty_one (f : Forces 5 2 21 N) : 501 ≤ N :=
  product_bound (a := 1) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide) 0 1 f

#print axioms Table.tensor_bound
#print axioms product_bound
#print axioms five_twenty_one
end Bounds558
