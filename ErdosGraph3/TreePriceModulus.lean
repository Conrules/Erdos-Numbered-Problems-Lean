import ErdosGraph3.TreePriceEta

/-!
# Variation of the cost of the complementary part

On (0,1/2], eta is decreasing and its decrease is at most the
increase in log x. Two applications of the tangent inequality
suffice, including near the excluded endpoint.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

variable {x y t u v p q z w a b d s l ε : ℝ}

lemma increment (p : 0 < x) (q : 0 < y) :
    x*(log y-log x) ≤ y-x := by
  have a := log_le_sub_one_of_pos (div_pos q p)
  rw [log_div q.ne' p.ne'] at a
  have b := mul_le_mul_of_nonneg_left a p.le
  rwa [mul_sub x (y/x),mul_div_cancel₀ _ p.ne',mul_one] at b

lemma identity (p : 0 < u) (q : 0 < x) :
    x*u*(eta u-eta x) =
      (x-u)*(-log (1-u)) - u*(1-x)*(log (1-u)-log (1-x)) := by
  unfold eta
  field_simp
  ring

lemma change (p : 0 < u) (q : u ≤ x) (h : x ≤ 1/2) :
    0 ≤ eta u - eta x ∧ eta u - eta x ≤ log x-log u := by
  have t := p.trans_le q
  have a : 0 < 1-u := by linarith
  have b : 0 < 1-x := by linarith
  have r := sub_nonneg.mpr q
  have g := identity p t
  constructor
  · apply nonneg_of_mul_nonneg_right _ (mul_pos t p)
    have l := mul_le_mul_of_nonneg_left (complement_log p (q.trans h)).2 r
    have j := mul_le_mul_of_nonneg_left (increment b a) p.le
    linarith only [g,l,j]
  have v : (1-u)*(eta u-eta x) ≤ x-u := by
    apply le_of_mul_le_mul_left _ (mul_pos t p)
    have l := mul_le_mul_of_nonneg_left (tangent a) r
    have j := mul_le_mul_of_nonneg_left (increment a b) (mul_pos p b).le
    linarith only [congrArg (fun z : ℝ => (1-u)*z) g,l,j]
  apply le_of_mul_le_mul_left _ a
  refine v.trans ?_
  have l := sub_nonneg.mpr (log_le_log p q)
  linarith only [increment t p,mul_le_mul_of_nonneg_right (show x ≤ 1-u by linarith) l]

theorem eta_modulus (p : 0 < x) (q : x ≤ 1/2) (a : 0 < u) (b : u ≤ 1/2) :
    eta u-eta x ≤ max 0 (log x-log u) := by
  rcases le_total x u with h|h
  · exact le_max_of_le_left (by linarith only [(change p h b).1])
  exact le_max_of_le_right (change a h q).2

#print axioms change
#print axioms eta_modulus
end Bounds564.Profile
