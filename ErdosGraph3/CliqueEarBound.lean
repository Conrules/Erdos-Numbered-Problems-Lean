import ErdosGraph3.CliqueEarAlternative

/-!
# An exact result for three-edge paths and a one-vertex bound for triangles

The core has arbitrary edges and the pattern uses at most
n−2 additional vertices, including the two on the new path.
With a clique core the upper bound is exact for a path
with different ends, as needed for this family in Erdős 545.
-/

noncomputable section
namespace Bounds545.Ear
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W} {b₀ : Bool}

variable {Z : Type} {H : SimpleGraph Z} {L M : Finset Z}


open Bounds87
variable [Fintype V]

theorem pair_bound [Fintype Z] (g : Model G A B b₀) (h : Model H L M b₀)
    (k : #A = n) (m : #L = n) (p : 128 ≤ n) (r : RamseyGaps.diag n ≤ N)
    (o : R n (n-1) + (2*n-2) + fee b₀ ≤ N)
    (s : A ∪ B = univ) (t : L ∪ M = univ) : graphRamsey G H ≤ N := by
  have y := (reserve_room (n+n) k.le (by have := g.small;omega : #B < #A)).trans (reserve_le p)
  have l : 0 < N := by omega
  let w : Nonempty (Fin N) := ⟨⟨0,l⟩⟩
  apply hit_upper
  intro C
  have a : #(univ : Finset (Fin N)) = N := by simp
  rcases alternatives g h k m p (r.trans a.ge) (o.trans a.ge) C with i|i
  · rw [s] at i; exact Or.inl i.copy
  rw [t] at i; exact Or.inr i.copy

theorem Model.bound (g : Model G A B b₀) (k : #A = n)
    (p : 128 ≤ n) (s : A ∪ B = univ) :
    diagonalGraphRamsey G ≤ RamseyGaps.diag n + fee b₀ :=
  pair_bound g g k k p (Nat.le_add_right _ _) (Nat.add_le_add_right
    (power (by omega : 5 ≤ n)) _) s s

theorem exact_ear (g : Model G A B false) (c : G.IsNClique n A)
    (p : 128 ≤ n) (s : A ∪ B = univ) : diagonalGraphRamsey G = RamseyGaps.diag n :=
  Nat.le_antisymm (g.bound c.card_eq p s)
    (clique_lower (c.card_eq ▸ c.isClique.card_le_cliqueNum))

theorem triangle (g : Model G A B true) (c : G.IsNClique n A)
    (p : 128 ≤ n) (s : A ∪ B = univ) :
    diagonalGraphRamsey G = RamseyGaps.diag n ∨
      (diagonalGraphRamsey G = RamseyGaps.diag n + 1 ∧
        RamseyGaps.diag n = R n (n-1) + (2*n-2)) := by
  have a := clique_lower (G := G) (c.card_eq ▸ c.isClique.card_le_cliqueNum)
  have b : diagonalGraphRamsey G ≤ RamseyGaps.diag n + 1 := g.bound c.card_eq p s
  have d := power (by omega : 5 ≤ n)
  by_cases e : RamseyGaps.diag n = R n (n-1) + (2*n-2)
  · omega
  exact Or.inl (Nat.le_antisymm
    (pair_bound g g c.card_eq c.card_eq p le_rfl (by simp [fee];omega) s s) a)

theorem erdos_545_ear (g : Model G A B false) (k : #A = n) (p : 128 ≤ n)
    (s : A ∪ B = univ) (t : ℕ) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) :=
  (g.bound k p s).trans (target_lower n t)

#print axioms pair_bound
#print axioms Model.bound
#print axioms exact_ear
#print axioms triangle
#print axioms erdos_545_ear
end Bounds545.Ear
