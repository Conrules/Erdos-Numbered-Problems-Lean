import ErdosGraph3.StarCubicInteger
import ErdosGraph3.StarCubicFew
import ErdosGraph3.StarCubicCross

/-!
# Offset three from even m = 30 onward

The estimate for 552(i) now holds for every even m ≥ 30.
The input bounds are entirely finite. First the coarse test
forces m−3 to be nonsquare. The component count leaves
m+8 = 4a² as the only possibility for an odd integer a.
This implies m≥92, where the refined estimates exclude it.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}

theorem no_frame30 (h : Frame G m) (ev : Even m) (l : 30 ≤ m) : False := by
  have e : Even (Fintype.card V) := by
    rw [h.size,add_assoc]
    exact (ev.mul_left _).add (by decide : Even (1+3:ℕ))
  let t := √(m:ℝ)
  have p : 0 ≤ t := Real.sqrt_nonneg _
  have g : t^2 = m := Real.sq_sqrt (Nat.cast_nonneg _)
  obtain ⟨a,z,w⟩ := fine_test h (by omega) e p g
  have r := h.second_weak
  have i := (third_bound h.toNear).1
  have j := h.third_sharp
  rw [h.size] at w r j
  push_cast at w r j
  have b : (30:ℝ) ≤ m := by exact_mod_cast l
  change Test m a t (second G) (third G) at w
  have q := clean30 b p g w
  have k := rough b g q (second_nonneg G) r i j
  have u := not_square l k
  have y : second G ≤ 8*((m:ℝ)+1) := by
    linarith only [h.second_trace,h.solids_loose (by omega) u]
  obtain ⟨v,d⟩ := only_eight l ev z (improve b g q y j) k.2
  have dl : (92:ℝ) ≤ m := by exact_mod_cast d
  have f := best dl g (clean92 dl p g w) (h.tight d u) j
  have f' : (m:ℤ)+8 < 4*a^2 := by exact_mod_cast f
  exact f'.ne v

theorem no_graph30 (ev : Even m) (l : 30 ≤ m)
    (sz : Fintype.card V = m^2+m+4) (g : Thin G) (f : ∀ x, m+1 ≤ G.degree x) : False := by
  have h : Near G m 3 := regular g (by rw [sz];ring) (by omega) f
  obtain ⟨w⟩ := frame h ev (by omega)
  exact no_frame30 w ev l

theorem star_upper30 (ev : Even m) (l : 30 ≤ m) :
    ramsey (m^2+3) ≤ m^2+m+4 :=
  ramsey_upper (d := m+1) (by omega) fun _ g f =>
    no_graph30 ev l (Fintype.card_fin _) g f

theorem degree_upper30 (ev : Even m) (l : 30 ≤ m) :
    force4 (m^2+m+4) ≤ m+1 :=
  force4_upper fun _ g f => no_graph30 ev l (Fintype.card_fin _) g f
#print axioms no_frame30
#print axioms no_graph30
#print axioms star_upper30
#print axioms degree_upper30
end Bounds552.Cubic
