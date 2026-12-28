import ErdosGraph3.CubePalette

/-!
# Arbitrary exact population count queries for each pair

The masks may overlap and may vary with the two directions.
Each query returns the exact number of ones in a mask, with
no restriction on how the tuple of answers is used. Coordinates
receive labels given by their bit vectors of mask memberships.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Palette

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V}
  {r N : ℕ} {f : Rules V}

def answers (A : Fin r → Finset V) (x : Finset V) (k : Fin r) :=
  Window.count (A k) x

def colors (A : Fin r → Finset V) (a : V) (k : Fin r) : Bool := decide (a ∈ A k)

omit [Fintype V] in
theorem same {A : Fin r → Finset V} {a b : V} {x : Finset V}
    (e : colors A a = colors A b) (u : a ∉ x) (v : b ∉ x) :
    answers A (insert a x) = answers A (insert b x) := by
  funext k
  exact Window.count_swap _ (by simpa only [colors,decide_eq_decide] using congrFun e k) u v

def Queries (N r : ℕ) (I : Finset V) (f : Rules V) :=
  ∃ A : V → V → Fin r → Finset V, ∀ i ∈ I, ∀ j ∈ I, i < j →
    ∃ g : (Fin r → ℕ) → Prop, Window.fault f i j (fun x => g (answers (A i j) x)) ≤
      1 / (N : ℝ)^2

theorem Queries.predict (a : Queries N r I f) : Predict (Fin r → Bool) N I f := by
  obtain ⟨A,h⟩ := a
  refine ⟨fun i j => colors (A i j),?_⟩
  intro i hi j hj lt
  obtain ⟨g,u⟩ := h i hi j hj lt
  refine ⟨_,?_,u⟩
  intro a _ b _ _ _ _ _ e x na nb
  exact iff_of_eq (congrArg g (same e na nb))

theorem Queries.supply (a : Queries N r I f) :
    Window.Supply N (bound N (2^r)) I f := by
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using a.predict.supply

def size (N r : ℕ) := N * (2*bound N (2^r))

theorem size_pos (n : 0 < N) (r : ℕ) : 0 < size N r :=
  Nat.mul_pos n (Nat.mul_pos (by decide) (bound_pos _ _))

end Palette

open SimpleGraph Filter
variable {N r n : ℕ} {ε : ℝ} {H : Graph n}

theorem erdos_86_count_queries (p : 0 < N) (l : Palette.size N r ≤ n) (h : H ≤ cube n)
    (a : Palette.Queries N r univ (edgeRule H)) (u : 6 ≤ (N : ℝ)*ε)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    2*(squareCount (cube n) : ℝ) ≤
      (N : ℝ)^4 * Palette.bound N (2^r) * squareCount H ∧ cycleGraph 4 ⊑ H := by
  have hn := (Palette.size_pos p r).trans_le l
  exact Window.conclusions (Window.graph p (a.supply.bounded (edge_blind H) p) hn l h u e) hn

theorem erdos_86_fixed_counts (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ r : ℕ, ∃ η : ℝ, 0 < η ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ cube n → Palette.Queries N r univ (edgeRule H) →
      (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
      η * squareCount (cube n) ≤ (squareCount H : ℝ) ∧ cycleGraph 4 ⊑ H := by
  obtain ⟨N,l⟩ := exists_nat_gt (6/ε)
  have b : 0 < (N : ℝ) := lt_trans (by positivity) l
  have p : 0 < N := by exact_mod_cast b
  have u := ((div_lt_iff₀ he).mp l).le
  refine ⟨N,p,fun r => ?_⟩
  have z : 0 < (N : ℝ)^4 * Palette.bound N (2^r) := by
    have a := Palette.bound_pos N (2^r)
    positivity
  refine ⟨_,div_pos (by norm_num : (0 : ℝ) < 2) z,?_⟩
  filter_upwards [eventually_ge_atTop (Palette.size N r)] with n hn H h a e
  have q := erdos_86_count_queries p hn h a u e
  exact ⟨by rw [div_mul_eq_mul_div,div_le_iff₀' z]; exact q.1,q.2⟩

#print axioms Palette.Queries.supply
#print axioms erdos_86_count_queries
#print axioms erdos_86_fixed_counts
end Bounds86
