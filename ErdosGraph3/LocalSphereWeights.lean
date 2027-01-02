import ErdosGraph3.LocalSphereScale

/-!
# A degree-sensitive refinement for bounded distance layers

The local edge cap also bounds the number of triangles on
each edge. Apply the degree weight from the work on Erdős 159
at the scale supplied by the core argument.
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

open Bounds159.Weight (Book shifted excess_eq excess_nonneg)

theorem book_gain (h : Book G S p) (g : Limited Gᶜ S K) (v : p ≤ d) (j : 1 ≤ d)
    (s : ∑ x ∈ S, deg G S x ≤ #S*d) :
    (#S:ℝ)*(log d - log ((p:ℝ)+2)) ≤ d*(K:ℝ) := by
  have a := Bounds159.Weight.order h g j s
  have t := mul_le_mul_of_nonneg_right a (excess_nonneg p d)
  have b := mul_le_mul_of_nonneg_left (shifted v) (Nat.cast_nonneg (α := ℝ) #S)
  rw [log_div (by positivity) (by positivity),excess_eq v] at b
  rw [excess_eq v] at t
  have w := log_le_log (show (0:ℝ) < d by exact_mod_cast j)
    (by linarith : (d:ℝ) ≤ d+2)
  linarith only [b,t,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α := ℝ) #S),
    show 0 ≤ (K:ℝ)*p by positivity]

theorem Fit.book (a : Fit (p+2) r k h) (l : 1 ≤ h)
    (g : Limit G (p+2) r) : Book G S p := by
  have v := Nat.le_mul_of_pos_right (k+1) l
  have j := a.cost
  have t := a.cap
  exact g.book (by omega) S

theorem Fit.refine (a : Fit (p+2) r k h) (l : 1 ≤ h) (s : S.Nonempty)
    (g : Limit G (p+2) r) (w : Limited Gᶜ S K) :
    ∃ u : ℕ, p+2 ≤ u ∧ u^h ≤ factor (p+2) k h * K ∧ #S ≤ (2*u)^(h+1) ∧
      (#S:ℝ)*(log (2*(u:ℝ)) - log ((p:ℝ)+2)) ≤ 2*u*(K:ℝ) := by
  obtain ⟨d,b,A,v,t,f⟩ := core G s
  obtain ⟨x,i⟩ := s
  obtain ⟨u,j,c,e,y⟩ := scale_degree a l (w.pos i)
    (degree g a t f (w.restrict v)) (b.order w)
  refine ⟨u,c,e,y,?_⟩
  have q : ∑ x ∈ S, deg G S x ≤ #S*(2*u) := by
    rw [handshake]
    refine (Nat.mul_le_mul_left 2 b.edges_le).trans ?_
    linarith only [Nat.mul_le_mul_left #S (show d ≤ u by omega)]
  have r := book_gain (a.book l g) w (by omega) (by omega) q
  push_cast at r
  exact r

#print axioms book_gain
#print axioms Fit.book
#print axioms Fit.refine
end Bounds667.Sphere
