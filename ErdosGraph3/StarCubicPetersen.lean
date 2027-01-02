import ErdosGraph3.StarCubicFour
import ErdosGraph3.StarPlaneUpper

/-!
# Sharp range of the offset-three upper bound for even parameters

The endpoints m=0 and m=2 fail by the pentagon and
Petersen graph, respectively. Check them as two small
tables of neighbourhoods and combine with the spectral
argument for every larger even parameter.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

private lemma lower_table {n d : ℕ} (t : Fin (n+d) → Finset (Fin (n+d)))
    (i : ∀ x y, y ∈ t x → x ∈ t y) (l : ∀ x, x ∉ t x)
    (a : ∀ x y, x ≠ y → #(t x ∩ t y) ≤ 1)
    (b : ∀ x, d ≤ #(t x)) : n+d+1 ≤ ramsey n := by
  let G : SimpleGraph (Fin (n+d)) := {
    Adj x y := y ∈ t x
    symm := ⟨i⟩
    loopless := ⟨l⟩ }
  apply ramsey_lower (G := G) (Fintype.card_fin _)
  · intro x y v w e s u j k
    exact card_le_one_iff.mp (a x y e) (mem_inter.mpr ⟨s,u⟩) (mem_inter.mpr ⟨j,k⟩)
  intro x
  have g : G.neighborFinset x = t x := by
    ext y
    exact G.mem_neighborFinset x y
  rw [← card_neighborFinset_eq_degree,g]
  exact b x

def pentagon : Fin 5 → Finset (Fin 5) :=
  ![{4,1},{0,2},{1,3},{2,4},{3,0}]

def petersen : Fin 10 → Finset (Fin 10) :=
  ![{4,1,5},{0,2,6},{1,3,7},{2,4,8},{3,0,9},
    {0,7,8},{1,8,9},{2,9,5},{3,5,6},{4,6,7}]

theorem value_3 : ramsey 3 = 6 := by
  refine le_antisymm (Plane.at_most 2 le_rfl (by decide)) ?_
  apply lower_table (n := 3) (d := 2) pentagon <;> decide +kernel

theorem value_7 : ramsey 7 = 11 := by
  refine le_antisymm (Plane.at_most 3 (by decide) (by decide)) ?_
  apply lower_table (n := 7) (d := 3) petersen <;> decide +kernel

theorem even_iff {m : ℕ} (ev : Even m) :
    ramsey (m^2+3) ≤ m^2+m+4 ↔ 4 ≤ m := by
  refine ⟨fun b => ?_,star_all ev⟩
  by_contra! u
  obtain ⟨k,hk⟩ := ev
  have : m = 0 ∨ m = 2 := by omega
  rcases this with rfl | rfl <;> norm_num [value_3,value_7] at b
#print axioms value_3
#print axioms value_7
#print axioms even_iff
end Bounds552.Cubic
