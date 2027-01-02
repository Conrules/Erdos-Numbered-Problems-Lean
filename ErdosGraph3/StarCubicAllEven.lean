import ErdosGraph3.StarCubicQuarticShift
import ErdosGraph3.StarCubicQuarticRange

/-!
# The offset-three upper bound for every even m at least six

At m=28, the defect component trace argument encounters
a square. The local transport and quartic estimates cover
this case directly. The result applies to arbitrary graphs
at the stated minimum degree. Regularity and the defect
matching are consequences.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {m : ℕ} {x y z a b c d e : V}


theorem no_frame28 (h : Frame G 28) : False := by
  have sz : Fintype.card V = 816 := h.size
  have ht : 5 ≤ √(28:ℝ) := by
    exact (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have e := sq_sqrt (by norm_num : (0:ℝ) ≤ 28)
  obtain ⟨a,_,v⟩ := test28 h ht e
  have l := h.exterior_sum
  have z := h.third_discount
  obtain ⟨ul,uu⟩ := fourth_bound h.toNear
  rw [h.second_exact] at uu
  rw [sz] at l z uu
  push_cast at l z uu
  have b := card_le_univ (solids G)
  rw [sz] at b
  exact quart_exclusion (by positivity : (0:ℝ) ≤ #(solids G)) (by exact_mod_cast b)
    (by linarith only [l]) (third_bound h.toNear).1 z ul uu ht e v

theorem no_frame_even (h : Frame G m) (ev : Even m) (l : 6 ≤ m) : False := by
  by_cases e : m = 28
  · subst m
    exact no_frame28 h
  exact no_frame_except h ev l e

theorem no_graph_even (ev : Even m) (l : 6 ≤ m) (sz : Fintype.card V = m^2+m+4)
    (g : Thin G) (f : ∀ x, m+1 ≤ G.degree x) : False := by
  have h : Near G m 3 := regular g (by rw [sz];ring) (by omega) f
  obtain ⟨w⟩ := frame h ev (by omega)
  exact no_frame_even w ev l

theorem star_even (ev : Even m) (l : 6 ≤ m) :
    ramsey (m^2+3) ≤ m^2+m+4 :=
  ramsey_upper (d := m+1) (by omega) fun _ g f =>
    no_graph_even ev l (Fintype.card_fin _) g f

theorem degree_even (ev : Even m) (l : 6 ≤ m) :
    force4 (m^2+m+4) ≤ m+1 :=
  force4_upper fun _ g f => no_graph_even ev l (Fintype.card_fin _) g f

theorem cycle_even (ev : Even m) (l : 6 ≤ m) (sz : Fintype.card V = m^2+m+4)
    (f : ∀ x, m+1 ≤ G.degree x) : cycleGraph 4 ⊑ G := by
  by_contra w
  exact no_graph_even ev l sz (thin_of_no_cycle w) f

theorem no_816 (g : SimpleGraph (Fin 816)) (i : ∀ x, 29 ≤ g.degree x) :
    cycleGraph 4 ⊑ g :=
  cycle_even (m := 28) (by decide) (by decide) (Fintype.card_fin _) i
#print axioms no_frame28
#print axioms star_even
#print axioms degree_even
#print axioms cycle_even
#print axioms no_816
end Bounds552.Cubic
