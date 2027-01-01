import ErdosGraph3.TrianglePotentialSum

/-!
# Reversing an oriented edge

Terms involving the degree of the other endpoint can be
bounded from below by terms depending only on the degree
of the current vertex. Use both orientations of each edge.
-/

noncomputable section
namespace Bounds544.Shearer
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {k m n d a b : ℕ}

def total (G : SimpleGraph V) (S : Finset V) (F : V → V → ℝ) :=
  ∑ x ∈ S, ∑ y ∈ near G S x, F x y

lemma flip (G : SimpleGraph V) (S : Finset V) (F : V → V → ℝ) :
    total G S F = total G S (fun x y => F y x) := by
  simp only [total,near,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases p : G.Adj x y
  · rw [if_pos p,if_pos p.symm]
  rw [if_neg p,if_neg (mt G.adj_symm p)]

lemma twice (G : SimpleGraph V) (S : Finset V) (F : V → V → ℝ) :
    total G S (fun x y => F x y + F y x) = total G S F + total G S F := by
  conv => rhs;rhs;rw [flip]
  simp only [total,sum_add_distrib]

theorem compare (G : SimpleGraph V) (S : Finset V) :
    (∑ x ∈ S, (deg G S x:ℝ)*(deg G S x-1:ℝ)*slope (deg G S x)) ≤
    ∑ x ∈ S, ∑ y ∈ near G S x, (deg G S y-1:ℝ)*slope (deg G S x) := by
  let F (x _ : V) := (deg G S x-1:ℝ)*slope (deg G S x)
  let K (x y : V) := (deg G S y-1:ℝ)*slope (deg G S x)
  have w : total G S F + total G S F ≤ total G S K + total G S K := by
    rw [← twice,← twice]
    refine sum_le_sum fun x i => sum_le_sum fun y j => ?_
    exact exchange (card_pos.mpr ⟨y,j⟩) (card_pos.mpr ⟨x,backward i j⟩)
  have l : total G S F ≤ total G S K := by linarith only [w]
  refine le_trans ?_ l
  exact le_of_eq (sum_congr rfl fun x _ => by rw [sum_const,nsmul_eq_mul,mul_assoc])

#print axioms flip
#print axioms twice
#print axioms compare
end Bounds544.Shearer
