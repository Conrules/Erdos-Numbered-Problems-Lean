import ErdosGraph3.JoinThetaLocal
import ErdosGraph3.JoinThetaEnergy

/-!
# Summing the local inequalities without a maximum-degree bound

For m oriented edges on n vertices, let R be the sum of
squared degrees and T the sum of squared codegrees. Then the
leading contribution cubed costs at most t(t−1)mnRT, and
the overlap contribution cubed at most 64t(t−1)TR².
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

variable [Fintype V]

def leading (G : SimpleGraph V) (t k : ℕ) := ∑ p ∈ arcs G, main G t k p.1 p.2
def error (G : SimpleGraph V) (t k : ℕ) := ∑ p ∈ arcs G, rest G t k p.1 p.2
def coeff (t : ℕ) := (t-1)*t
def linear (t k : ℕ) := 2*(1+5*fee t k)

theorem total (G : SimpleGraph V) (t k : ℕ) :
    fourth G ≤ leading G t k + error G t k + linear t k * second G := by
  have z := sum_le_sum (s := arcs G) fun p _ => charge_parts G t k p.1 p.2
  rw [total_charge] at z
  simp only [sum_add_distrib,← Finset.mul_sum,from_left,from_right] at z
  exact z.trans_eq (by unfold leading error linear; ring)

theorem leading_cube (ht : 0 < t) (free : ¬cone t k ⊑ G) :
    (leading G t k)^3 ≤ coeff t * (2*G.edgeSet.ncard) * Fintype.card V *
      second G * fourth G := by
  have z := nat_cube_sum (S := arcs G)
    (f := fun p => main G t k p.1 p.2) (a := fun _ => coeff t)
    (b := fun p => D G p.1*D G p.2) (c := fun p => D G p.1*D G p.2)
    (fun p h => (main_cube (mem_box.mp h).2.2 ht free).trans_eq (by unfold coeff; ring))
  rw [sum_const,smul_eq_mul,arc_size,mul_assoc _ (∑ p ∈ arcs G, D G p.1*D G p.2),← sq] at z
  exact (z.trans (Nat.mul_le_mul_left _ (products_sq G))).trans_eq (by ring)

theorem error_cube (ht : 0 < t) (free : ¬cone t k ⊑ G) :
    (error G t k)^3 ≤ 64*coeff t*fourth G*(second G)^2 := by
  have z := nat_cube_sum (S := arcs G)
    (f := fun p => rest G t k p.1 p.2)
    (a := fun p => 64*coeff t*#(joint G p.1 p.2)^2)
    (b := fun p => D G p.2) (c := fun p => D G p.2)
    (fun p h => (rest_cube (mem_box.mp h).2.2 ht free).trans_eq (by unfold coeff; ring))
  rw [← Finset.mul_sum,from_right,mul_assoc _ (second G),← sq] at z
  exact z.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (arc_fourth G)))

#print axioms total
#print axioms leading_cube
#print axioms error_cube
end Bounds766.Join
