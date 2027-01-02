import ErdosGraph3.SplitMomentFifth

/-!
# Kernels over a common outside space

Both duplications have the same outside measure. The two
vertex measures and the edge kernel may depend on the outside
variable. The products are allowed to be unnormalized.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

variable {S : Type} [Fintype S] {w : S → ℝ}
  {M L E δ θ : ℝ}

structure Net (S : Type) where
  X : Type
  Y : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  μ : S → X → ℝ
  ν : S → Y → ℝ
  W : S → X → Y → ℝ
  left : ∀ s i, 0 ≤ μ s i
  right : ∀ s j, 0 ≤ ν s j
  pos : ∀ s i j, 0 ≤ W s i j

attribute [instance] Net.fx Net.fy

namespace Net

variable (N : Net S)

def slice (s : S) := integral (N.μ s) (N.ν s) (N.W s)
def cost (s : S) := cubic (N.μ s) (N.ν s) (N.W s)

def mass (w : S → ℝ) := ∑ s, w s * N.slice s
def total (w : S → ℝ) := ∑ s, w s * N.cost s

def cols : Net S where
  X := N.X
  Y := N.Y × N.Y
  μ := N.μ
  ν s := twice (N.ν s)
  W s := double (N.W s)
  left := N.left
  right s _ := mul_nonneg (N.right s _) (N.right s _)
  pos s _ _ := mul_nonneg (N.pos s _ _) (N.pos s _ _)

def rows : Net S where
  X := N.Y
  Y := N.X × N.X
  μ := N.ν
  ν s := twice (N.μ s)
  W s := double (Function.swap (N.W s))
  left := N.right
  right s _ := mul_nonneg (N.left s _) (N.left s _)
  pos s _ _ := mul_nonneg (N.pos s _ _) (N.pos s _ _)

omit [Fintype S] in
theorem slice_nn (s : S) : 0 ≤ N.slice s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (N.left s _) (N.right s _)) (N.pos s _ _)

omit [Fintype S] in
theorem cost_nn (s : S) : 0 ≤ N.cost s := T_pos _

theorem combine (p : ∀ s, 0 ≤ w s) (m : 0 < M) (l : 0 < L) (e : 0 < E)
    (g : M^3*L^2 ≤ E^5) (h : N.mass w ≤ M)
    (u : N.cols.total w ≤ L) (v : N.rows.total w ≤ L) : N.total w ≤ E :=
  merge (a := N.slice) (b := N.cols.cost) (c := N.rows.cost) (f := N.cost) p
    N.slice_nn N.cols.cost_nn N.rows.cost_nn
    (fun s => two_copies (N.left s) (N.right s) (N.pos s)) m l e g h u v

end Net

#print axioms Net.combine
end Bounds562.Cubic
