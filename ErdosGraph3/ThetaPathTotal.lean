import ErdosGraph3.ThetaPathWalks

/-!
# An explicit bound on the number of three-edge walks

The matching argument charges t(t−1) per ordered pair of
endpoints. Heavy steps cost at most 2t times the degree second
moment in each direction. For the remaining overlaps we pay t
times that moment.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y a b u v : V}
  {t n k l m : ℕ} {S T : Finset (V × V)} {p q : V × V}

variable [Fintype V]

def overlap (G : SimpleGraph V) (t : ℕ) (x b : V) := G.Adj x b ∧ ¬ Heavy G t x b

lemma price (G : SimpleGraph V) (P : V → V → Prop) (d : ℕ)
    (w : ∀ b, prefixCount G P b ≤ D G b * d) :
    walks G P ≤ d * ∑ b, D G b ^ 2 := by
  rw [walks_eq,Finset.mul_sum]
  exact sum_le_sum fun b _ => (Nat.mul_le_mul_left _ (w b)).trans_eq (by ring)

lemma heavy_cost (no : ¬theta t ⊑ G) :
    walks G (Heavy G t) ≤ 2*t * ∑ b, D G b ^ 2 := by
  apply price
  intro b
  rw [prefix_last]
  have h (a) (ha : a ∈ ns G b) :
      #((ns G a).filter (fun x => Heavy G t x b)) ≤ 2*t := by
    simp_rw [heavy_comm G t _ b]
    exact heavy_budget no (mem_ns.mp ha).ne
  simpa only [sum_const,smul_eq_mul,D] using sum_le_sum h

lemma overlap_cost (G : SimpleGraph V) (t : ℕ) :
    walks G (overlap G t) ≤ t * ∑ b, D G b ^ 2 := by
  apply price
  intro b
  rw [prefix_first]
  have h (x : V) : (if overlap G t x b then #(joint G x b) else 0) ≤
      (if G.Adj b x then t else 0) := by
    by_cases m : overlap G t x b
    · rw [if_pos m,if_pos m.1.symm]
      exact le_of_not_gt fun e => m.2 (Or.inr e)
    simp [m]
  have v := sum_le_sum (s := univ) fun x _ => h x
  refine v.trans_eq ?_
  rw [← sum_filter,sum_const,smul_eq_mul]
  rfl

lemma partition_cost (G : SimpleGraph V) (t : ℕ) (x y a b : V) :
    cost G (fun _ _ => True) x y a b ≤
    (if Light G t x y a b then 1 else 0) + cost G (Heavy G t) x y a b +
    cost G (Heavy G t) y x b a + cost G (overlap G t) x y a b := by
  by_cases w : Walk3 G x y a b
  · have r : Walk3 G y x b a := ⟨w.2.2,w.2.1.symm,w.1⟩
    simp only [cost,Light,overlap,w,r,true_and,if_true]
    split_ifs <;> first | omega | grind
  simp [cost,w]

theorem weight_upper (no : ¬theta t ⊑ G) :
    weight G ≤ (t-1)*t * (Fintype.card V)^2 + 5*t * (∑ x, D G x ^ 2) := by
  have m := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ =>
    sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ =>
      partition_cost G t x y a b
  have w (y x : V) : (∑ a, ∑ b, cost G (Heavy G t) y x b a) =
      ∑ b, ∑ a, cost G (Heavy G t) y x b a := sum_comm
  simp only [sum_add_distrib,w] at m
  have f : (∑ x, ∑ y, ∑ b, ∑ a, cost G (Heavy G t) y x b a) =
      walks G (Heavy G t) := sum_comm
  rw [f] at m
  have z := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ)
    fun y _ => light_bound no x y
  simp only [sum_const,smul_eq_mul,card_univ] at z
  rw [← total_walks]
  exact m.trans ((by
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add z (heavy_cost no))
      (heavy_cost no)) (overlap_cost G t) : _ ≤
        Fintype.card V * (Fintype.card V * ((t-1)*t)) +
          2*t * (∑ x, D G x ^ 2) + 2*t * (∑ x, D G x ^ 2) + t * (∑ x, D G x ^ 2)).trans_eq (by ring))

#print axioms heavy_cost
#print axioms overlap_cost
#print axioms weight_upper
end Bounds766.Theta
