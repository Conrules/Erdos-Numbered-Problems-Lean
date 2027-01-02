import ErdosGraph3.LocalSphereCorrection
import ErdosGraph3.LocalSphereDivisor

/-!
# Logarithmic improvement on every divisor family

For p = t h + 1 and t ≥ 2, increase the edge count from
E−t to E−t+1. The lower bound there is of order at least
(n log n)^(h/(h+1)), with explicit constants and threshold.
The t = 2 case applies at the penultimate index for odd p.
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

theorem enhanced (a : Fit p r k h) (l : 1 ≤ h) (e : r+q = p.choose 2)
    (s : p^(2*(h+1)) ≤ n) :
    ((n:ℝ)*log n)^h ≤ multiplier p k h * (H p q n:ℝ)^(h+1) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le
    (show 2 ≤ p by have := a.cost;have := Nat.le_mul_of_pos_right (k+1) l;omega)
  rw [add_comm 2 p] at a e s ⊢
  have y : 1 ≤ n := (Nat.one_le_pow _ _ (by omega)).trans s
  obtain ⟨G,g,w⟩ := extremal e n
  obtain ⟨u,_,b,j,m⟩ := a.refine l (show (univ : Finset (Fin n)).Nonempty from
    ⟨⟨0,y⟩,mem_univ _⟩) g w
  rw [card_univ,Fintype.card_fin] at j m
  exact raise s b j m

theorem divisor_bound (l : 2 ≤ t) (j : 1 ≤ h) (v : t*h+1 = p)
    (s : p^(2*(h+1)) ≤ n) :
    ((n:ℝ)*log n)^h ≤ multiplier p (t-1) h * (H p (Sphere.before p t+1) n:ℝ)^(h+1) := by
  have b : 3 ≤ p := by have := Nat.mul_le_mul l j;omega
  have a : t ≤ p-1 := by have := Nat.le_mul_of_pos_right t j;omega
  have e : t ≤ Sphere.endpoint p := by
    unfold Sphere.endpoint
    have := pairs (show 1 ≤ p-1 by omega)
    omega
  refine enhanced (r := p+t-3) ⟨by omega,by rw [Nat.sub_add_cancel (by omega : 1 ≤ t),v],
    by omega⟩ j ?_ s
  rw [pairs (by omega : 1 ≤ p),before,Sphere.endpoint]
  unfold Sphere.endpoint at e
  omega

theorem odd_log (l : 1 ≤ h) (s : (2*h+1)^(2*(h+1)) ≤ n) :
    ((n:ℝ)*log n)^h ≤ multiplier (2*h+1) 1 h *
      (H (2*h+1) ((2*h).choose 2) n:ℝ)^(h+1) := by
  have g := divisor_bound (t := 2) le_rfl l rfl s
  have a := Nat.choose_pos (show 2 ≤ 2*h by omega)
  rwa [show before (2*h+1) 2 + 1 = (2*h).choose 2 by
    rw [before,Sphere.endpoint,Nat.add_sub_cancel];omega] at g

#print axioms enhanced
#print axioms divisor_bound
#print axioms odd_log
end Bounds667.Sphere
