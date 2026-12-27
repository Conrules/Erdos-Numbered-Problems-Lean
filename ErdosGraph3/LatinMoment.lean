import ErdosGraph3.LatinFibre

/-!
# An upper second-moment obstruction for the eight-colour K(2,4)

Write n = 8d+1. For ordered pairs of distinct vertices x,y let
L count the other vertices z with c(x,z)=c(y,z). Let M count
those z with this colour also equal to c(x,y). If no rainbow
K(2,4) exists, then
  sum (L^2 + 2 M) <= n d (d-1) (63d+8).
There is also an explicit supersaturation estimate when this
bound is exceeded. Compare the lower moment bound in
RainbowBiclique. Neither condition is an equivalence.
-/

noncomputable section
namespace Bounds811.Latin
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {c : V → V → I} {d : ℕ}

def moment (c : V → V → I) :=
  ∑ x, ∑ r ∈ univ.erase x, ((agreement c x r)^2 + 2*mono c x r)

private theorem sum_off (h : Balanced c d) (x : V) :
    ∑ r ∈ univ.erase x, agreement c x r = 8*d*(d-1) := by
  have a : ∑ r, agreement c x r = 8*d^2 := by
    have v := h.total x
    rw [Fintype.card_fin] at v
    exact_mod_cast v
  have b : agreement c x x = 8*d := by
    have v := h.self_agree x
    rw [Fintype.card_fin] at v
    exact_mod_cast v
  rw [← sum_erase_add _ _ (mem_univ x),b] at a
  rw [Nat.mul_sub,Nat.mul_one]
  rw [show 8*d*d = 8*d^2 by ring]
  omega

private theorem service (c : V → V → I) :
    (∑ p, budget c p) = ∑ x, ∑ r ∈ univ.erase x, ∑ p, pay c x r p := by
  have e (p x : V) : pay c x x p = 0 := by simp [pay,distance,clash]
  unfold budget
  rw [sum_comm]
  have q (r) : (∑ p, ∑ x, pay c x r p) = ∑ x, ∑ p, pay c x r p := sum_comm
  simp only [q]
  rw [sum_comm (s := univ) (t := univ) (f := fun r x => ∑ p, pay c x r p)]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_erase_add _ _ (mem_univ x)]
  simp only [e,sum_const_zero,add_zero]

theorem budget_moment (h : Balanced c d) :
    (∑ p, budget c p) + moment c = (Fintype.card V)^2*8*d*(d-1) := by
  have one (x : V) : (∑ r ∈ univ.erase x, ∑ p, pay c x r p) +
      (∑ r ∈ univ.erase x, ((agreement c x r)^2 + 2*mono c x r)) =
      Fintype.card V * (8*d*(d-1)) := by
    rw [← sum_add_distrib,← sum_off h x,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [← add_assoc]
    exact fibre h (mem_erase.mp hr).1.symm
  rw [service,moment,← sum_add_distrib]
  simp only [one,sum_const,smul_eq_mul,card_univ]
  ring

theorem moment_density (h : Balanced c d) :
    2*d^3 * moment c ≤ Fintype.card V * totalCopies c +
      2*d^3 * (Fintype.card V*d*(d-1)*(63*d+8)) := by
  by_cases ne : Nonempty V
  · obtain ⟨v⟩ := ne
    have size := h.order v
    rw [Fintype.card_fin] at size
    have a := sum_le_sum (s := univ) fun p _ => local_density h p
    simp only [sum_const,smul_eq_mul,card_univ,sum_add_distrib,← mul_sum] at a
    have b := congrArg (fun k => (2*d^3)*k) (budget_moment h)
    rw [size] at a b ⊢
    cases d with
    | zero => simp
    | succ t =>
      rw [Nat.succ_sub_one] at b ⊢
      linarith only [a,b]
  · let : IsEmpty V := not_nonempty_iff.mp ne
    simp [moment]

theorem moment_upper (h : Balanced c d) (no : ∀ x y, ¬ RainbowAt c x y) :
    moment c ≤ Fintype.card V*d*(d-1)*(63*d+8) := by
  have a := sum_le_sum (s := univ) fun p _ => local_necessary h p no
  rw [sum_const,sum_add_distrib,sum_const,smul_eq_mul,smul_eq_mul,card_univ] at a
  have b := budget_moment h
  by_cases ne : Nonempty V
  · obtain ⟨v⟩ := ne
    have size := h.order v
    rw [Fintype.card_fin] at size
    rw [size] at a b ⊢
    cases d with
    | zero => simp at b ⊢; omega
    | succ t =>
      rw [Nat.succ_sub_one] at b ⊢
      linarith only [a,b]
  · let : IsEmpty V := not_nonempty_iff.mp ne
    simp [moment]

theorem high_agreement (h : Balanced c d)
    (high : Fintype.card V*d*(d-1)*(63*d+8) < moment c) :
    ∃ x y, RainbowAt c x y := by
  by_contra! no
  exact high.not_ge (moment_upper h no)

#print axioms moment_density
#print axioms moment_upper
#print axioms high_agreement
end Bounds811.Latin
