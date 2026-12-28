import ErdosGraph3.CubeStreamCount

/-!
# Supersaturation from predicting just the product collisions

For any pair i < j, compare the two possible single insertions
at a lower corner. Only when their products coincide is a test
required. The test may depend arbitrarily on i, j and the three
ordered products outside the pair. It need only name the complete
parallel pair in the case of a unique such pair.

A small total number of wrong predictions then forces many full
squares at product collisions. There is no assumption that edge
membership itself is computed by the group. The constants coming
from the three-interval theorem are very large.

See https://www.erdosproblems.com/86. This is a partial result.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Stream

variable {V : Type*} [LinearOrder V] {G : Type*} [Group G]
  {i j k : V} {x y : Finset V} {g : V → G}

def viaProducts (g : V → G) (D : V → V → G → G → G → Prop) : Forecast V :=
  fun i j x => D i j (word g (pre x i)) (word g (middle x i j)) (word g (post x j))

theorem viaProducts_test (I : Finset V) (g : V → G) (D : V → V → G → G → G → Prop) :
    CollisionTest I g (viaProducts g D) := by
  intro i _ j _ _ x y _ _ _ _ _ _ a b c
  rw [viaProducts,viaProducts,a,b,c]

end Stream

open SimpleGraph Bounds86.Stream
variable {n N : ℕ} {H : Graph n} {r ε : ℝ} {P : Forecast (Fin n)}
  {G : Type*} [Group G] {g : Fin n → G}

theorem erdos_86_product_collisions (a : CollisionTest univ g P) (hr : 0 < r)
    (m : colors univ (effective g) ≤ r) (hn : 0 < n) (hp : 0 < N)
    (l : 2 * (Window.depthLimit N : ℝ) * (N * r) ≤ n)
    (h : H ≤ cube n) (u : 6 ≤ (N : ℝ)*ε)
    (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ))
    (e : factor N r * countAt (misread g (edgeRule H) P) ≤
      2 * (squareCount (cube n) : ℝ)) :
    2 * (squareCount (cube n) : ℝ) < factor N r * countAt (matched g (edgeRule H)) ∧
      cycleGraph 4 ⊑ H :=
  positive_match hn (collision_counts a hr m hn hp l h u b) e

theorem erdos_86_group_prediction [Fintype G] (g : Fin n → G)
    (D : Fin n → Fin n → G → G → G → Prop)
    (hn : 0 < n) (hp : 0 < N) (l : Window.size N * Fintype.card G ≤ n)
    (h : H ≤ cube n) (u : 6 ≤ (N : ℝ)*ε)
    (b : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ))
    (e : factor N (Fintype.card G) * countAt (misread g (edgeRule H) (viaProducts g D)) ≤
      2 * (squareCount (cube n) : ℝ)) :
    2 * (squareCount (cube n) : ℝ) <
      factor N (Fintype.card G) * countAt (matched g (edgeRule H)) ∧ cycleGraph 4 ⊑ H := by
  apply erdos_86_product_collisions (viaProducts_test univ g D)
    (Nat.cast_pos.mpr Fintype.card_pos) (colors_le _ _) hn hp _ h u b e
  have v : ((Window.size N * Fintype.card G : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr l
  simp only [Window.size,Nat.cast_mul,Nat.cast_ofNat] at v
  linarith only [v]

#print axioms Stream.viaProducts_test
#print axioms erdos_86_product_collisions
#print axioms erdos_86_group_prediction
end Bounds86
