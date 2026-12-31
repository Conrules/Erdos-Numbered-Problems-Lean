import ErdosGraph3.CubeMinusEdgePrune

/-!
# An explicit upper bound for the cube with one edge deleted

For arbitrary simple graphs, the threshold is at most
(√2/2) n^(3/2) + 504 n^(5/4) edges, in the sense of
the maximum number of edges avoiding the pattern.
No assumptions on degrees or bipartiteness remain.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

open Real
variable {d t m C E L N R : ℝ}

variable {X Y : ℝ}

lemma partition_loss (G : SimpleGraph V) (h : univ ⊆ U ∪ S) :
    volume G ≤ arcs G U U + 2 * arcs G univ S := by
  have b := arcs_cover G univ h
  have a := arcs_cover G U h
  have r := arcs_mono G (Subset.refl S) (subset_univ U)
  rw [arcs_flip G univ S]
  rw [arcs_flip G U univ] at b
  have c : arcs G univ univ = volume G := by simp only [arcs,into,inter_univ,volume,D]
  omega

theorem volume_upper (no : ¬cutCube ⊑ G) :
    (volume G:ℝ) ≤ √2*Fintype.card V*√(Fintype.card V) +
      1008*Fintype.card V*√(√(Fintype.card V)) := by
  let X := √(Fintype.card V)
  let Y := √X
  have x : 0 ≤ X := sqrt_nonneg _
  have y : 0 ≤ Y := sqrt_nonneg _
  have hx : X^2 = Fintype.card V := sq_sqrt (by positivity)
  have hy : Y^2 = X := sq_sqrt x
  change (volume G:ℝ) ≤ √2*Fintype.card V*X + 1008*Fintype.card V*Y
  by_cases h : 64 ≤ X
  · have p : 0 < (Fintype.card V:ℝ) := by nlinarith
    have j : 0 < Y := by nlinarith
    let U := univ.filter (fun z => 1024*D G z ≤ Fintype.card V)
    let S := univ.filter (fun z => Fintype.card V ≤ 1024*D G z)
    have all : univ ⊆ U ∪ S := by
      intro z _
      simp [U,S,le_total]
    have b : (volume G:ℝ) ≤ arcs G U U + 2*(arcs G univ S:ℝ) := by
      exact_mod_cast partition_loss G all
    have u := light_set no h hy y hx.symm (U := U) fun _ r => (mem_filter.mp r).2
    have s := heavy_cost no (U := S) (fun _ r => (mem_filter.mp r).2) p j hy
    have k : (#U:ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ U
    have a := mul_le_mul_of_nonneg_right k (show 0 ≤ √2*X by positivity)
    have d := mul_le_mul_of_nonneg_right k y
    linarith only [b,u,s,a,d]
  have w : X ≤ 8*Y := by nlinarith
  have z : 4*X ≤ √2*X + 1008*Y := by
    linarith only [w,y,mul_nonneg (sqrt_nonneg 2) x]
  have u : (volume G:ℝ) ≤ 4*Fintype.card V*X := volume_rough no
  linarith only [u,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (Fintype.card V))]

theorem edge_upper (no : ¬cutCube ⊑ G) :
    (G.edgeSet.ncard:ℝ) ≤ √2/2*Fintype.card V*√(Fintype.card V) +
      504*Fintype.card V*√(√(Fintype.card V)) := by
  have e : (volume G:ℝ) = 2*G.edgeSet.ncard := by exact_mod_cast total_degree G
  linarith only [e,volume_upper no]

theorem extremal_upper (n : ℕ) :
    (extremalNumber n cutCube:ℝ) ≤ √2/2*n*√(n:ℝ) + 504*n*√(√(n:ℝ)) := by
  obtain ⟨J,f,h⟩ := maximal_free n (H := cutCube) (by rw [cut_size]; decide)
  rw [← h]
  simpa only [Fintype.card_fin] using edge_upper (G := J) f

#print axioms partition_loss
#print axioms volume_upper
#print axioms edge_upper
#print axioms extremal_upper
end Bounds766.EdgeCube
