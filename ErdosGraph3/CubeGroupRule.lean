import ErdosGraph3.CubeSnapshot
import ErdosGraph3.CubeDynamicBound

/-!
# The half-density bound for group products read in order

For each direction the decision may be any function of the ordered
products before and after that direction. The alphabet of group
elements is shared across the directions. Even an infinite group
works if few effective letters occur on average. The individual
letters need neither commute nor belong to a single conjugacy class.

See https://www.erdosproblems.com/86. This is a restricted case.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] {G : Type*} [Group G]
  {I : Finset V} {f : Rules V} {g : V → G}

/-- A different readout may be used in each direction. -/
def Reads (I : Finset V) (g : V → G) (f : Rules V) :=
  ∀ i ∈ I, ∀ x y, Same g i x y → f i x = f i y

theorem reads_of_sides (h : ∀ i ∈ I, ∀ x y, word g (pre x i) = word g (pre y i) →
    word g (post x i) = word g (post y i) → f i x = f i y) : Reads I g f :=
  fun i hi x y s => h i hi x y s.left s.right

theorem Reads.organized (h : Reads I g f) : Organized I (effective g) f := by
  intro x a i hi j hj k hk l y u v
  exact h i (mem_filter.mp hi).1 _ _ (same_on_part hj hk l u v)

open SimpleGraph
variable {r : ℝ} {n : ℕ} {H : Graph n} {w : Fin n → G}

theorem graph_upper {C : Type*} {c : Finset (Fin n) → Fin n → C}
    (p : Partition univ c) (o : Organized univ c (edgeRule H))
    (l : colors univ c ≤ r) (h : H ≤ cube n) (q : ¬cycleGraph 4 ⊑ H) :
    4 * (H.edgeSet.ncard : ℝ) ≤ ((n : ℝ) + 2 * Real.sqrt (r*n) + 6*r) * 2^n := by
  have v := moving_bound p o (edge_square_free q) (edge_blind H) l
  rw [card_univ,Fintype.card_fin] at v
  rw [← edge_identity h,mul_comm _ ((2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (by linarith only [v]) (by positivity)

theorem upper (a : Reads univ w (edgeRule H)) (l : colors univ (effective w) ≤ r)
    (h : H ≤ cube n) (q : ¬cycleGraph 4 ⊑ H) :
    4 * (H.edgeSet.ncard : ℝ) ≤ ((n : ℝ) + 2 * Real.sqrt (r*n) + 6*r) * 2^n :=
  graph_upper (effective_partition _ w) a.organized l h q

end Stream

open SimpleGraph Bounds86.Stream
variable {n : ℕ} {H : Graph n} {G : Type*} [Group G] {g : Fin n → G} {r ε : ℝ}

theorem erdos_86_group_products (h : H ≤ cube n) (a : Stream.Reads univ g (edgeRule H))
    (l : colors univ (effective g) ≤ r)
    (e : ((n : ℝ) + 2 * Real.sqrt (r*n) + 6*r) * 2^n < 4 * (H.edgeSet.ncard : ℝ)) :
    cycleGraph 4 ⊑ H :=
  by_contra fun q => (Stream.upper a l h q).not_gt e

theorem erdos_86_finite_group [Fintype G] (hn : 0 < n) (h : H ≤ cube n)
    (a : Stream.Reads univ g (edgeRule H))
    (l : Real.sqrt ((Fintype.card G : ℝ)*n) + 3 * Fintype.card G < ε * n)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) : cycleGraph 4 ⊑ H := by
  apply erdos_86_group_products h a (colors_le _ _)
  have u : (2 : ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [u]
  linarith only [e,mul_lt_mul_of_pos_right l (by positivity : (0 : ℝ) < 2^(n-1))]

#print axioms Stream.reads_of_sides
#print axioms Stream.upper
#print axioms erdos_86_group_products
#print axioms erdos_86_finite_group
end Bounds86
