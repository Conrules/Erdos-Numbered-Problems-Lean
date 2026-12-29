import ErdosGraph3.DiagonalRamseyBudget

/-!
# Erdős 567. A stronger red target and a larger blue degeneracy range

The target H has no isolated vertices. For the red
three-cube one can replace the earlier factor 15728640
by 30720. The proof gives the same bound with a long
diagonal added to the red cube.
-/

noncomputable section
namespace Bounds567.Diagonal
open Finset SimpleGraph Real Bounds567.Packing Bounds766.Join
open Bounds766.Squares
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  {N d : ℕ} {r p : ℝ}

theorem diagonal_ramsey (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 12 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (hd : 30720*(d:ℝ) ≤ (N:ℝ)^((2:ℝ)/5) * log N) :
    cone 2 0 ⊑ G ∨ H ⊑ Gᶜ := by
  apply or_iff_not_imp_left.mpr
  intro no
  obtain ⟨r,one,sz,_,w⟩ := root_window (X := N)
    (by exact_mod_cast show 1 ≤ N from pos)
  have z : 0 < r := by linarith
  have ord : 6*Fintype.card W ≤ N := by
    have := size_no_isolates H active
    omega
  rcases le_total r (3/2) with left|right
  · have t := small_budget no one eq sz
    obtain ⟨B,u,v⟩ := select eq (by positivity) t
    obtain ⟨x,hx,m⟩ := exists_max_image B (deg G B) (card_pos.mp (by omega))
    rw [w] at hd
    exact direct pos eq ord u m (v x hx) low (small_degree one left sz hd)
  have t := large_budget no right eq sz
  rw [← w] at t
  obtain ⟨B,u,v⟩ := select eq (by positivity) t
  have res : Restricted G 4 3 :=
    restricted_of_missing le_rfl (fun e => no (in_pair.trans e))
  exact transfer eq pos (by positivity) ord edges u v res low hd (fun _ => above)

theorem erdos_567_cube (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (eq : Fintype.card V = N) (pos : 0 < N) (active : ∀ x, ∃ y, H.Adj x y)
    (edges : 12 * #H.edgeFinset ≤ N) (low : Degenerate H univ d)
    (hd : 30720*(d:ℝ) ≤ (N:ℝ)^((2:ℝ)/5) * log N) :
    Cube.Q3 ⊑ G ∨ H ⊑ Gᶜ :=
  (diagonal_ramsey G H eq pos active edges low hd).imp_left (fun c => cube_inside_cone.trans c)

#print axioms diagonal_ramsey
#print axioms erdos_567_cube
end Bounds567.Diagonal
