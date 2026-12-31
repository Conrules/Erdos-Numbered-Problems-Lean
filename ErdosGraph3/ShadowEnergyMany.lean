import ErdosGraph3.ShadowEnergySelect

/-!
# A root carrying many fresh high-scoring vertices

When the score of A is large we can find a root with
more than r|A| selected vertices, as long as at most rn
columns are unavailable.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

omit [Fintype V] in
lemma System.root (b : System G B h κ) (p : 1 ≤ h) (q : 0 < r)
    (a : mass (select G B h κ r A C i) ≤ r*mass A) :
    ∑ x ∈ A, load B h κ (mean G A) i x ≤
      3*(h:ℝ)^2*r*mass A + h*(∑ x ∈ A, hit B C i x) := by
  have t := sum_le_sum (s := A) (fun x e => b.charge p q i A C x e)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← sum_filter,
    sum_const,nsmul_eq_mul] at t
  have c : A.filter (fun x => x ∈ select G B h κ r A C i) = select G B h κ r A C i := by
    ext x
    exact mem_filter.trans ⟨fun d => d.2,fun d => ⟨(selected d).1,d⟩⟩
  rw [c] at t
  have u : (h:ℝ) ≤ (h:ℝ)^2 := by
    rw [sq]; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast p)
  have w := mul_le_mul a u (Nat.cast_nonneg _ : (0:ℝ) ≤ h) (mul_nonneg q.le (mass_nn A))
  unfold mass at *
  linarith only [t,w]

lemma System.many (b : System G B h κ) (p : 1 ≤ h) (q : 0 < r)
    (t : 4*(h:ℝ)*r*order V*mass A < ∑ x ∈ A, score G h κ (mean G A) x)
    (c : mass C ≤ r*order V) :
    ∃ i, r*mass A < mass (select G B h κ r A C i) := by
  by_contra! e
  have a := sum_le_sum (s := univ) (fun i _ => b.root p q (e i))
  rw [b.aggregate,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum] at a
  have m := mul_le_mul_of_nonneg_left (b.hit_bound C A) (Nat.cast_nonneg h : (0:ℝ) ≤ h)
  have y := mul_le_mul_of_nonneg_left c (mul_nonneg (sq_nonneg (h:ℝ)) (mass_nn A))
  have z := mul_lt_mul_of_pos_left t (show 0 < (h:ℝ) by
    exact_mod_cast (show 0 < h from p))
  unfold order at *
  linarith only [a,m,y,z]

#print axioms System.root
#print axioms System.many
end Bounds1178.Energy
