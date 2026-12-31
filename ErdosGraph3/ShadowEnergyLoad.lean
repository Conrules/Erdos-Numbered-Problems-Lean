import ErdosGraph3.ShadowEnergyOptimal

/-!
# Counting the optimal score at all roots

An incidence at i contributes the total of the h other
column means minus κ/2. Thus a large score forces
many incidences with a surplus over κ/2.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

def load (B : V → V → Finset V) (h κ : ℕ) (u : V → ℝ) (i x : V) :=
  ∑ y ∈ B i x, (u y - rate h κ)

lemma rate_mul (p : 1 ≤ h) : (h:ℝ) * rate h κ = κ/2 := by
  have q : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h from p)
  rw [rate,← mul_div_assoc,div_eq_div_iff (by positivity) (by norm_num)]
  ring

omit [Fintype V] in
lemma System.load_eq (b : System G B h κ) (p : 1 ≤ h) (u : V → ℝ) (i x : V) :
    load B h κ u i x = (∑ y ∈ B i x, u y) - κ*unitAt G.Adj i x / 2 := by
  rw [load,sum_sub_distrib,sum_const,nsmul_eq_mul]
  change _ - mass (B i x) * rate h κ = _
  rw [b.degree,mul_right_comm,rate_mul p]
  ring

omit [Fintype V] in
lemma System.load_le (b : System G B h κ) (p : 1 ≤ h) (q : ∀ y, u y ≤ 1) (i x : V) :
    load B h κ u i x ≤ h := by
  have t := sum_le_sum (s := B i x) fun y _ => q y
  rw [sum_const,nsmul_eq_mul,mul_one] at t
  rw [b.load_eq p]
  refine (sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (unit_nn G i x)) (by norm_num))).trans ?_
  exact t.trans (b.bound i x)

lemma System.aggregate (b : System G B h κ) (A : Finset V) :
    ∑ i, ∑ x ∈ A, load B h κ (mean G A) i x =
      h * ∑ x ∈ A, score G h κ (mean G A) x := by
  rw [sum_comm,value,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [show ∑ i, load B h κ (mean G A) i x =
      ∑ y, h * unitAt G.Adj x y * (mean G A y - rate h κ) from
    b.exchange x (fun y => mean G A y - rate h κ)]
  simp only [mul_sum,mul_assoc]

#print axioms rate_mul
#print axioms System.load_eq
#print axioms System.load_le
#print axioms System.aggregate
end Bounds1178.Energy
