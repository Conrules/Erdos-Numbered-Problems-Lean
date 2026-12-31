import ErdosGraph3.EvenBridgeSizes

/-!
# Using the characteristic-two polarity palettes

The palette on q³ vertices uses q² crossing colours.
For all large odd powers of two, the additional colours
needed within the parts number at most q²/100000. This
supplies every base needed by the interval argument.
-/

noncomputable section
namespace Bounds555.Bridge
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {a b k m n p q r s B N : ℕ} {x y z : ℝ}

open Filter Real
open scoped Topology

theorem bases : ∀ᶠ i : ℕ in atTop, BaseCase (size i) := by
  obtain ⟨M,h⟩ := eventually_atTop.1 (six_family.leftover (by decide)
    (by decide) (by norm_num : (0:ℝ) < 1/100000))
  filter_upwards [eventually_ge_atTop M] with i e
  let q := 2^(2*i+1)
  have g : M ≤ q^2 := (e.trans (index_lt i).le).trans
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  obtain ⟨k,b,l⟩ := h _ g
  refine ⟨q^2+k,Suzuki.expand i k b,?_⟩
  have a : mass (size i) = (q:ℝ)^2 := by
    change (↑(q^3):ℝ)^(power 2) = _
    rw [Nat.cast_pow]
    exact restored 2 q
  rw [a,Nat.cast_add,Nat.cast_pow,slack]
  rw [Nat.cast_pow] at l
  linarith only [l]

theorem budget : ∀ᶠ n : ℕ in atTop, Fits n (1654/1000*mass n) := by
  obtain ⟨N,h⟩ := ready
  obtain ⟨M,g⟩ := eventually_atTop.1 bases
  filter_upwards [eventually_ge_atTop (size (M+3*N))] with n j
  obtain ⟨i,a,b,c⟩ := consecutive (N := M+3*N) (n := n) (by omega)
  exact h.cover ((show 3*N ≤ i by omega).trans (index_le i)) (g i (by omega)) b c
#print axioms bases
#print axioms budget
end Bounds555.Bridge
