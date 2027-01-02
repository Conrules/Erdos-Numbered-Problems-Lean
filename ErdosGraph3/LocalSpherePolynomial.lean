import ErdosGraph3.LocalSphereGrowth
import ErdosGraph3.LocalSphereCore

/-!
# Power law from constrained distance layers

The degeneracy witness and the final distance layer give
an inequality in integers for every positive graph order.
No degree assumption remains.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

def factor (p k h : ℕ) := (p+k+1)^h*k^(h+1)

lemma Fit.factor_pos (a : Fit p r k h) : 0 < factor p k h := by
  have u := a.pos
  unfold factor
  positivity

theorem degree (g : Limit G p r) (a : Fit p r k h)
    (s : S.Nonempty) (f : Floor G S d) (u : Limited Gᶜ S K) :
    (d+1)^h ≤ factor p k h * K := by
  have p₁ := a.cost
  have k₁ := a.pos
  unfold factor
  by_cases l : d ≤ p+k
  · obtain ⟨x,v⟩ := s
    have w := u.pos v
    rw [mul_assoc]
    exact (Nat.pow_le_pow_left (Nat.succ_le_succ l) h).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have t := alpha (d := d-k) g (fun x i => le_trans (by omega) (f x i))
    a s (by rwa [Nat.sub_add_cancel (by omega : k ≤ d)]) u
  have b : d+1 ≤ (p+k+1)*(d-k) := by
    have w := Nat.le_mul_of_pos_right (p+k) (by omega : 0 < d-k)
    rw [Nat.add_mul,one_mul]
    omega
  refine (Nat.pow_le_pow_left b h).trans ?_
  rw [mul_pow,mul_assoc,mul_comm (k^(h+1))]
  exact Nat.mul_le_mul_left _ t

theorem order (g : Limit G p r) (a : Fit p r k h)
    (s : S.Nonempty) (u : Limited Gᶜ S K) :
    #S^h ≤ factor p k h * K^(h+1) := by
  obtain ⟨d,b,A,v,w,f⟩ := core G s
  refine (Nat.pow_le_pow_left (b.order u) h).trans ?_
  rw [mul_pow]
  exact (Nat.mul_le_mul_left (K^h) (degree g a w f (u.restrict v))).trans_eq (by ring)

theorem polynomial (a : Fit p r k h) (e : r+q = p.choose 2) (l : 1 ≤ n) :
    n^h ≤ factor p k h * (H p q n)^(h+1) := by
  obtain ⟨G,g,u⟩ := extremal e n
  have s : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,l⟩,mem_univ _⟩
  simpa only [card_univ,Fintype.card_fin] using order g a s u

#print axioms Fit.factor_pos
#print axioms degree
#print axioms order
#print axioms polynomial
end Bounds667.Sphere
