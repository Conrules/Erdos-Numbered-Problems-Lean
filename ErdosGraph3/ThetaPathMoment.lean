import ErdosGraph3.ThetaPathCharge
import ErdosGraph3.ThetaPathTotal

/-!
# Summing the degree charge in both orientations

The cubic estimate is expressed by linear inequalities in
the edge count. This makes removal of a low-degree vertex
compatible with every choice of the test parameter.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y a b u v : V}
  {t n k l m : ℕ} {S T : Finset (V × V)} {p q : V × V}

variable [Fintype V]

variable {r c : ℝ}

lemma flip_price (G : SimpleGraph V) (f : V → ℝ) :
    (∑ x, ∑ y ∈ ns G x, f y) = ∑ x, ∑ _y ∈ ns G x, f x := by
  simp only [ns,sum_filter]
  rw [sum_comm]
  simp only [adj_comm]

lemma price_sum (G : SimpleGraph V) (f : V → ℝ) :
    (∑ x, ∑ y ∈ ns G x, (f x + f y)) = 2 * ∑ x, D G x * f x := by
  simp only [sum_add_distrib]
  rw [flip_price G f,← two_mul]
  simp only [sum_const,nsmul_eq_mul,D]

theorem moment (G : SimpleGraph V) (hc : 0 < c) (hr : 0 ≤ r) (w : c ≤ 2*r)
    (h : ∀ x, c ≤ 2*(D G x : ℝ)) :
    6*r^2 * (2*G.edgeSet.ncard) + 2*c * (∑ x, (D G x : ℝ)^2) ≤
      2*(weight G : ℝ) + 2*(Fintype.card V : ℝ)*(2*r^3+3*c*r^2) := by
  have p (x) : 0 < (D G x : ℝ) := by linarith [h x]
  have z := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := ns G x)
    fun y _ => charge (p x) (p y) hc (h x) (h y) hr w
  have e : (∑ x, ∑ _y ∈ ns G x, 6*r^2) = 6*r^2 * (2*G.edgeSet.ncard) := by
    have v : (∑ x, (D G x : ℝ)) = 2*G.edgeSet.ncard := by exact_mod_cast total_degree G
    simp only [sum_const,nsmul_eq_mul,← Finset.sum_mul,← v,D]
    ring
  have a := price_sum G (fun x => (D G x : ℝ))
  have b := price_sum G (fun x => toll c r (D G x))
  have u (x) : (D G x : ℝ) * toll c r (D G x) = 2*r^3+3*c*r^2 := by
    have := p x
    unfold toll
    field_simp
  have j : (∑ x, ∑ y ∈ ns G x, (D G x : ℝ)*D G y) = weight G := by
    unfold weight
    push_cast
    rfl
  simp only [u,sum_const,nsmul_eq_mul,card_univ] at b
  have i : (∑ x, ∑ y ∈ ns G x, ((D G x : ℝ) + D G y)) = 2 * ∑ x, (D G x : ℝ)^2 := by
    simpa only [sq] using a
  simp only [mul_assoc (2 : ℝ),add_assoc,sum_add_distrib] at z
  rw [e] at z
  simp only [← Finset.mul_sum] at z j
  simp only [sum_add_distrib] at b
  rw [i,j,b] at z
  linarith only [z]

#print axioms price_sum
#print axioms moment
end Bounds766.Theta
