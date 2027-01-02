import ErdosGraph3.StarCubicEstimate
import ErdosGraph3.StarCubicInterval

/-!
# Offset three for every sufficiently large even m

In the notation of Erdős 552(i), for every even m ≥ 2²⁰
the star on m²+3 leaves has Ramsey number at most m²+m+4
against a four-cycle. The bound saves one over the general
Parsons estimate. We also give the degree version for 85.

The sign-count approach is inspired by Kawane (Zenodo 24952193)
and Alcántara (github.com/juanfran/erdos-552-cycle-star, 1875435).
Here the four-vertex component bound and the cubic term in the
sign polynomial handle the last possible even offset between
successive squares. We make no assertion about priority.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

theorem no_frame (h : Frame G m) (ev : Even m) (l : 1048576 ≤ m) : False := by
  have e : Even (Fintype.card V) := by
    rw [h.size,add_assoc]
    exact (ev.mul_left _).add (by decide : Even (1+3:ℕ))
  let t := √(m:ℝ)
  have p : 0 ≤ t := Real.sqrt_nonneg _
  have g : t^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨a,_,w⟩ := obstruction h (by omega) e p g
  have r := h.second_weak
  obtain ⟨i,j⟩ := third_bound h.toNear
  rw [h.size] at w r j
  push_cast at w r j
  have b : (1048576:ℝ) ≤ m := by exact_mod_cast l
  change |err m a t (second G) (third G)| * t ≤ _ at w
  have q := clean b p g w
  have k := coarse b g (bounds b q (second_nonneg G) r i j)
  have s := h.sharp_second (by omega) (nonsquare l k)
  have f := sharp b g q s j
  have f' : (m:ℤ)+8 < 4*a^2 := by exact_mod_cast f
  have k' : 4*a^2 < (m:ℤ)+10 := by exact_mod_cast k.2
  obtain ⟨y,yy⟩ := ev
  omega

theorem no_graph (ev : Even m) (l : 1048576 ≤ m)
    (sz : Fintype.card V = m^2+m+4) (g : Thin G) (f : ∀ x, m+1 ≤ G.degree x) : False := by
  have h : Near G m 3 := regular g (by rw [sz];ring) (by omega) f
  obtain ⟨w⟩ := frame h ev (by omega)
  exact no_frame w ev l

theorem star_upper (ev : Even m) (l : 1048576 ≤ m) :
    ramsey (m^2+3) ≤ m^2+m+4 :=
  ramsey_upper (d := m+1) (by omega) fun _ g f =>
    no_graph ev l (Fintype.card_fin _) g f

theorem degree_upper (ev : Even m) (l : 1048576 ≤ m) :
    force4 (m^2+m+4) ≤ m+1 :=
  force4_upper fun _ g f => no_graph ev l (Fintype.card_fin _) g f
#print axioms no_frame
#print axioms no_graph
#print axioms star_upper
#print axioms degree_upper
end Bounds552.Cubic
