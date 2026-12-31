import ErdosGraph3.PartiteMatrixBound

/-!
# Using the matrix bound at uniformity two

The rows are indexed by one-point sets and the columns by
points. Each edge gives two entries. An all-ones submatrix
would give all edges of a complete bipartite graph.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


variable [Fintype V]

lemma boxes_two (a : ¬ContainsBox H 2 r) :
    Matrix.Free (stars H) (level V 1) univ r r := by
  intro D _ i
  exact one (common_size (H := H) (t := 1) (D := D))
    (fun p => a (extend_box i p))

lemma two_count (w : Uniform H 2) :
    Matrix.entries (stars H) (level V 1) univ = 2 * #H := by
  simpa only [Matrix.entries,Matrix.row,univ_inter] using first_moment (t := 1) w

theorem two_raw (p : 2 ≤ r) {x : ℝ} (z : 0 ≤ x) (i : (n:ℝ) ≤ x^r) :
    2*(boxNumber n 2 r : ℝ) ≤
      (x^(r-1)+↑(r-2 : ℕ))*n + (↑(r-1 : ℕ):ℝ)*x^(r+(r-2)) := by
  obtain ⟨A,w,h,j⟩ := achieves n 2 (by omega : 0 < r)
  have l : (#(level (Fin n) 1) : ℝ) ≤ x^r := by simpa [level] using i
  have b := Matrix.balanced (boxes_two h) p z l
  rw [two_count w,j,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at b
  exact b

theorem two (p : 2 ≤ r) {x : ℝ} (z : 0 ≤ x) (i : (n:ℝ) = x^r) :
    2*(boxNumber n 2 r : ℝ) ≤
      (n:ℝ)*(x^(r-1) + ↑(r-1 : ℕ)*x^(r-2) + ↑(r-2 : ℕ)) := by
  refine (two_raw p z i.le).trans_eq ?_
  rw [i,pow_add]
  ring

#print axioms boxes_two
#print axioms two_count
#print axioms two_raw
#print axioms two
end Bounds1158
