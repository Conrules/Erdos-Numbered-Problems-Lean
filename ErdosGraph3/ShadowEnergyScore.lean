import ErdosGraph3.ShadowEnergyWeights

/-!
# A quadratic potential for the shadow matrix

On a row set A the optimal coefficient in column y is its
relative degree d(y) in A. The resulting score divided by
|A| is the sum of d(y)² − κd(y)/(2h) over all columns.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

def rate (h : ℕ) (κ : ℕ := 1) : ℝ := κ / (2*(h:ℝ))

def entry (G : SimpleGraph V) (h κ : ℕ) (u : V → ℝ) (x y : V) :=
  (2*u y - rate h κ) * unitAt G.Adj x y - (u y)^2

def score (G : SimpleGraph V) (h κ : ℕ) (u : V → ℝ) (x : V) :=
  ∑ y, entry G h κ u x y

def col (G : SimpleGraph V) (A : Finset V) (y : V) :=
  ∑ x ∈ A, unitAt G.Adj x y

def mean (G : SimpleGraph V) (A : Finset V) (y : V) :=
  col G A y / mass A

omit [Fintype V] in
lemma col_le (G : SimpleGraph V) (A : Finset V) (y : V) :
    col G A y ≤ mass A := by
  exact (sum_le_sum (s := A) fun x _ => unit_le G x y).trans (by simp [mass])

omit [Fintype V] in
lemma mean_unit (G : SimpleGraph V) (A : Finset V) (y : V) :
    0 ≤ mean G A y ∧ mean G A y ≤ 1 := by
  have a : 0 ≤ col G A y := sum_nonneg fun x _ => unit_nn G x y
  refine ⟨div_nonneg a (mass_nn A),?_⟩
  rcases (mass_nn A).eq_or_lt with m | m
  · simp [mean,← m]
  exact (div_le_iff₀ m).mpr (by simpa using col_le G A y)

omit [Fintype V] in
lemma mean_eq (G : SimpleGraph V) (A : Finset V) (y : V) :
    mass A * mean G A y = col G A y := by
  rcases (mass_nn A).eq_or_lt with m | m
  · have p : 0 ≤ col G A y := sum_nonneg fun x _ => unit_nn G x y
    rw [← m,zero_mul]
    exact le_antisymm p ((col_le G A y).trans m.ge)
  exact mul_div_cancel₀ _ m.ne'

lemma total_score (G : SimpleGraph V) (h κ : ℕ) (u : V → ℝ) (A : Finset V) :
    ∑ x ∈ A, score G h κ u x =
      ∑ y, ((2*u y - rate h κ)*col G A y - mass A*(u y)^2) := by
  unfold score
  rw [sum_comm]
  simp only [entry,sum_sub_distrib,sum_const,nsmul_eq_mul,mass,col,← mul_sum]

#print axioms col_le
#print axioms mean_unit
#print axioms mean_eq
#print axioms total_score
end Bounds1178.Energy
