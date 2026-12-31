import ErdosGraph3.ShadowCliqueForm

/-!
# Centering the clique form at a trial density

An ordered-pair sum of a function of just one endpoint
is its degree-weighted sum. Symmetry lets the two linear
terms use the same endpoint.
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

abbrev pairs (G : SimpleGraph V) := cells G.Adj univ univ

lemma sum_left (G : SimpleGraph V) (v : V → ℝ) :
    ∑ p ∈ pairs G, v p.1 = ∑ x, deg G x * v x := weighted G.Adj univ univ v

lemma sum_right (G : SimpleGraph V) (v : V → ℝ) :
    ∑ p ∈ pairs G, v p.2 = ∑ p ∈ pairs G, v p.1 := by
  have t (p : V × V) (m : p ∈ pairs G) : p.swap ∈ pairs G := by
    obtain ⟨x,y⟩ := p
    exact mem_cells.mpr ⟨mem_univ _,mem_univ _,(mem_cells.mp m).2.2.symm⟩
  exact sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) t t
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

lemma center_pair (s b x y : ℝ) :
    s*((x-b)*(y-b))+(x-b)^2 =
    s*(x*y)+x^2 - (s+2)*b*x - s*b*y + (s+1)*b^2 := by ring

lemma centered (G : SimpleGraph V) (v : V → ℝ) (s b : ℝ) :
    form G s (fun x => v x-b) =
      s*(∑ p ∈ pairs G, v p.1*v p.2) + (∑ p ∈ pairs G, (v p.1)^2) -
        2*(s+1)*b*(∑ p ∈ pairs G, v p.1) + (s+1)*b^2*total G := by
  have q : (#(pairs G):ℝ) = total G := (total_eq G).symm
  change (∑ p ∈ pairs G, (s*((v p.1-b)*(v p.2-b))+(v p.1-b)^2)) = _
  simp only [center_pair,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  rw [sum_right,q]
  ring

lemma pair_product (G : SimpleGraph V) (W : V → V → ℝ) :
    ∑ p ∈ pairs G, ∑ z, W p.1 z * W p.2 z = mixed G W W := by
  rw [pairs,cells,sum_filter,sum_product]
  simp only [mixed,unitAt,ite_mul,one_mul,zero_mul]

#print axioms sum_left
#print axioms sum_right
#print axioms centered
#print axioms pair_product
end Bounds1178.Cliques
