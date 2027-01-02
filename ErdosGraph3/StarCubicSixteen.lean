import ErdosGraph3.StarCubicCut
import ErdosGraph3.StarCubicLayers
import ErdosGraph3.StarCubicTriangle

/-!
# The critical degree sixteen count by elementary incidence bounds

Adapt the endpoint argument of Alcántara, section 6.
Testing both incidences against 11 and using the exact
congruence suffices. We do not require the full expander
mixing estimate.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


namespace EvenDegree

variable (h : Near G 15 3)

include h

theorem heavy16 : (#(heavy G 2):ℝ) ≤ 68 := by
  have e : Fintype.card V = 244 := h.size
  have t := sparse h (by decide) (by decide)
  have r := triangle h (by decide)
  rw [e] at t r
  push_cast at t
  have u : (#(heavy G 2):ℝ) < 71 := by
    by_contra! u
    linarith only [t,u,sq_nonneg ((#(heavy G 2):ℝ)-71)]
  have i : #(heavy G 2) < 71 := by exact_mod_cast u
  exact_mod_cast (show #(heavy G 2) ≤ 68 by omega)

theorem hub16 : (#(hubs G):ℝ) ≤ 125 := by
  have e : Fintype.card V = 244 := h.size
  have t := h.three_hubs (by decide)
  have r := cut h (hubs G) (hubs G) 6 11 (by norm_num) (fun _ b =>
    (h.hubs_bound le_rfl b).trans (by norm_num))
  rw [e] at t r
  push_cast at t r
  have u : (#(hubs G):ℝ) ≤ 160 := by
    by_contra! u
    linarith only [t,u,sq_nonneg ((#(hubs G):ℝ)-160)]
  by_contra! v
  linarith only [r,v,mul_nonneg (sub_nonneg.mpr v.le) (sub_nonneg.mpr u)]

theorem layers16 (b : 60 ≤ (#(heavy G 2):ℝ)) :
    (#(actives G):ℝ)+#(fulls G) ≤ 250 := by
  have e : Fintype.card V = 244 := h.size
  have r := cut h (actives G) (fulls G) 6 11 (by norm_num) (fun _ i => full_bound h i)
  have a := vacant h
  rw [e] at r a
  push_cast at r
  have q : (#(actives G):ℝ)+#(heavy G 2) ≤ 244 := by exact_mod_cast a
  have p : (#(actives G):ℝ) ≤ 184 := by linarith only [q,b]
  have u : (#(fulls G):ℝ) ≤ #(actives G) := by
    rw [Nat.cast_le]
    apply card_le_card
    intro x i
    have v : 1 < #((gap G).neighborFinset x) := by
      rw [card_neighborFinset_eq_degree,h.missing]; decide
    obtain ⟨y,f,z,g,n⟩ := one_lt_card.mp v
    rw [mem_neighborFinset] at f g
    exact mem_filter.mpr ⟨mem_univ _,y,z,f,g,(mem_filter.mp i).2 y z f g n⟩
  by_cases c : (#(actives G):ℝ) ≤ 125
  · linarith only [c,u]
  have v := lt_of_not_ge c
  linarith only [r,v,mul_nonneg (sub_nonneg.mpr v.le) (sub_nonneg.mpr p)]

theorem combined16 : 40*(#(heavy G 2):ℝ) + second G ≤ 3470 := by
  by_cases b : 60 ≤ (#(heavy G 2):ℝ)
  · linarith only [heavy16 h,layers h,hub16 h,layers16 h b]
  have q := h.three_second
  rw [show Fintype.card V = 244 from h.size,Nat.cast_ofNat] at q
  linarith only [b,q,hub16 h]

end EvenDegree
#print axioms EvenDegree.heavy16
#print axioms EvenDegree.hub16
#print axioms EvenDegree.layers16
#print axioms EvenDegree.combined16
end Bounds552.Cubic
