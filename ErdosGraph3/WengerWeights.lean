import ErdosGraph3.WengerCentre

/-!
# Two integer weight inequalities for short paths

Each vertex of degree d can contribute floor(B/d) at every
incident edge. With B=12 this covers a target of 13 at every
edge together with the path count. With B=6 the target is 8
when neither endpoint is a leaf.
-/

noncomputable section
namespace Bounds766.Wenger
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {i j : ℕ}

lemma unit_swap (i j : ℕ) : units i j = units j i := by
  simp [units,mul_comm]

lemma pay_thirteen (a : 1 ≤ i) (b : 1 ≤ j) :
    13 ≤ units i j + 12/i + 12/j := by
  wlog h : i ≤ j generalizing i j
  · have v := this b a (by omega)
    rw [unit_swap]
    omega
  unfold units
  by_cases p : 5 ≤ i
  · refine le_trans (le_trans ?_ (Nat.le_add_right ..)) (Nat.le_add_right ..)
    have : 4*4 ≤ (i-1)*(j-1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases i
  · refine le_trans ?_ (Nat.le_add_right ..)
    omega
  · by_cases q : 7 ≤ j
    · refine le_trans ?_ (Nat.le_add_right ..)
      rw [show 2-1=1 by decide,one_mul]; omega
    interval_cases j <;> decide
  · by_cases q : 5 ≤ j
    · refine le_trans ?_ (Nat.le_add_right ..)
      have : 2*4 ≤ (3-1)*(j-1) := Nat.mul_le_mul (by decide) (by omega)
      omega
    interval_cases j <;> decide
  refine le_trans ?_ (Nat.le_add_right ..)
  have : 3*3 ≤ (4-1)*(j-1) := Nat.mul_le_mul (by decide) (by omega)
  omega

lemma pay_eight (a : 2 ≤ i) (b : 2 ≤ j) :
    8 ≤ units i j + 6/i + 6/j := by
  wlog h : i ≤ j generalizing i j
  · have v := this b a (by omega)
    rw [unit_swap]
    omega
  unfold units
  by_cases p : 4 ≤ i
  · refine le_trans (le_trans ?_ (Nat.le_add_right ..)) (Nat.le_add_right ..)
    have : 3*3 ≤ (i-1)*(j-1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  interval_cases i
  · by_cases q : 5 ≤ j
    · refine le_trans ?_ (Nat.le_add_right ..)
      rw [show 2-1=1 by decide,one_mul]; omega
    interval_cases j <;> decide
  by_cases q : 4 ≤ j
  · refine le_trans ?_ (Nat.le_add_right ..)
    have : 2*3 ≤ (3-1)*(j-1) := Nat.mul_le_mul (by decide) (by omega)
    omega
  interval_cases j; decide

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {x y a b u v : V} {p q : V × V} {k n m t l : ℕ}

variable [Fintype V]

lemma fees (G : SimpleGraph V) (m : ℕ) :
    (∑ a, ∑ _b ∈ ns G a, m / D G a) ≤ Fintype.card V*m := by
  have s := sum_le_sum (s := univ) (fun a : V => fun _ => Nat.mul_div_le m (D G a))
  simpa only [sum_const,smul_eq_mul,card_univ,D] using s

lemma fees_rev (G : SimpleGraph V) (m : ℕ) :
    (∑ a, ∑ b ∈ ns G a, m / D G b) ≤ Fintype.card V*m := by
  have s := fees G m
  simp only [ns,sum_filter] at s ⊢
  rw [sum_comm]
  simpa only [adj_comm] using s

theorem Clear.weighted (s : Clear G) (p : G.IsBipartite)
    (w : ∀ a b, G.Adj a b → t ≤ units (D G a) (D G b) + m/D G a + m/D G b) :
    4*t*G.edgeSet.ncard ≤ (Fintype.card V)^2 + 4*m*Fintype.card V := by
  have d := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := ns G a)
    fun b hb => w a b (mem_ns.mp hb)
  have g : (∑ a, ∑ _b ∈ ns G a, t) = 2*G.edgeSet.ncard*t := by
    simp only [sum_const,smul_eq_mul,← Finset.sum_mul]
    exact congrArg (· * t) (total_degree G)
  rw [g] at d
  simp only [sum_add_distrib] at d
  have u := s.total p
  rw [centre] at u
  linarith only [d,u,fees G m,fees_rev G m]

#print axioms pay_thirteen
#print axioms pay_eight
#print axioms Clear.weighted
end Bounds766.Wenger
