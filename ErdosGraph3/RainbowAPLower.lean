import ErdosGraph3.RainbowAPArea

/-!
# Erdős 810. A lower bound in terms of r₄(n)

For every n, the construction has at least
(2(n−1)r₄(n) + r₄(n)² − 4)/16 edges. This supplies
the factor n in the progression-based lower bound, with
an explicit constant and a positive quadratic correction.

See the discussion following Theorem 6.3 of
Burr, Erdős, Graham and Sós, J. Graph Theory 13 (1989),
p. 273. The displayed r₄ bound there omits the factor n.
-/

noncomputable section
namespace Bounds810.AP
open Finset SimpleGraph
open scoped Classical

variable {n m b h u v d e k : ℕ} {x y z w : Fin n} {S T : Finset ℕ}

theorem from_set (e : n = m+b) (a : m ≤ b) (w : b ≤ m+1)
    (t : S ⊆ range b) (g : FourFree S) :
    ∃ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      Rainbow G c ∧ 2*m*#S + #S^2 ≤ 4*G.edgeSet.ncard+1 := by
  let p := bip n m (m/2) S
  refine ⟨graph p,hue _ (paint m b (m/2)),rainbow p (latin e t g _),?_⟩
  rw [count_graph,count e]
  exact area a w rfl t

theorem lower_half (n : ℕ) :
    ∃ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      Rainbow G c ∧ 2*(n/2)*r4 ((n+1)/2) + (r4 ((n+1)/2))^2 ≤ 4*G.edgeSet.ncard+1 := by
  obtain ⟨a,b,d⟩ := best_spec ((n+1)/2)
  rw [← d]
  exact from_set (by omega) (by omega) (by omega) a b

theorem lower (n : ℕ) :
    ∃ (G : SimpleGraph (Fin n)) (c : Fin n → Fin n → Fin n),
      Rainbow G c ∧ 2*(n-1)*r4 n + (r4 n)^2 ≤ 16*G.edgeSet.ncard+4 := by
  obtain ⟨G,c,a,t⟩ := lower_half n
  have b := r4_split (show n ≤ 2*((n+1)/2) by omega)
  have u := Nat.mul_le_mul (show 2*(n-1) ≤ 4*(n/2) by omega) b
  exact ⟨G,c,a,by linarith only [u,Nat.pow_le_pow_left b 2,t]⟩

#print axioms from_set
#print axioms lower_half
#print axioms lower
end Bounds810.AP
