import ErdosGraph3.RainbowSquareCells
import ErdosGraph3.RainbowSquareRemoval

/-!
# Keeping only locally unique colours

Delete each edge with a repeated colour at either end.
The number deleted is at most the number of repeated
ordered incidences.
-/

noncomputable section
namespace Bounds810
open Finset SimpleGraph
open scoped Classical

variable {V K : Type*} {G : SimpleGraph V} {c : V → V → K}
  {a b d x y z w : V} {i j : K} {n : ℕ}

variable [Fintype V]

def clean (G : SimpleGraph V) (c : V → V → K) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ next G c x y = y ∧ next G c y x = x
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma clean_proper (G : SimpleGraph V) (c : V → V → K) : Proper (clean G c) c := by
  intro x y z h k e
  by_contra g
  have t : 1 < #(star G c x (c x y)) := one_lt_card_iff.mpr
    ⟨y,z,mem_star.mpr ⟨h.1,rfl⟩,mem_star.mpr ⟨k.1,e.symm⟩,g⟩
  exact next_ne h.1 t h.2.1

lemma clean_rainbow (r : Rainbow G c) : Rainbow (clean G c) c :=
  ⟨fun _ _ h => r.1 _ _ h.1,fun _ _ _ _ h => r.2 _ _ _ _
    ⟨h.1,h.2.1.1,h.2.2.1.1,h.2.2.2.1.1,h.2.2.2.2.1⟩⟩

lemma cell_count (G : SimpleGraph V) :
    #(cells G.Adj univ univ) = 2 * G.edgeSet.ncard := by
  rw [cells,card_filter,sum_product]
  have t (x : V) : ∑ y, (if G.Adj x y then 1 else 0) = G.degree x := by
    rw [← card_filter,← card_neighborFinset_eq_degree]
    congr 1
    ext
    simp
  simp_rw [t]
  rw [sum_degrees_eq_twice_card_edges,← Set.ncard_coe_finset,coe_edgeFinset]

theorem clean_cost (G : SimpleGraph V) (c : V → V → K) :
    G.edgeSet.ncard ≤ (clean G c).edgeSet.ncard + #(bad G c) := by
  have h : cells G.Adj univ univ ⊆
      cells (clean G c).Adj univ univ ∪ bad G c ∪ (bad G c).image Prod.swap := by
    rintro ⟨x,y⟩ p
    have a := (mem_cells.mp p).2.2
    by_cases t : next G c x y = y
    · by_cases u : next G c y x = x
      · exact mem_union_left _ (mem_union_left _ (mem_cells.mpr
          ⟨mem_univ _,mem_univ _,a,t,u⟩))
      exact mem_union_right _ (mem_image.mpr ⟨(y,x),
        mem_filter.mpr ⟨mem_univ _,a.symm,u⟩,rfl⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,t⟩))
  have a := (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_image_le))
  rw [cell_count,cell_count] at a
  omega

open Filter

theorem clean_approx {ε : ℝ} (h : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (G : SimpleGraph (Fin m)) (c : Fin m → Fin m → K),
      Rainbow G c → (G.edgeSet.ncard:ℝ) ≤ (clean G c).edgeSet.ncard + ε * m^2 := by
  filter_upwards [removal_size h] with m hm
  intro G c r
  have a := bad_bound r (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at a
  exact le_trans (by exact_mod_cast clean_cost G c :
    (G.edgeSet.ncard : ℝ) ≤ (clean G c).edgeSet.ncard + (#(bad G c):ℝ)) (by gcongr)

#print axioms clean_approx
#print axioms clean_proper
#print axioms clean_rainbow
#print axioms cell_count
#print axioms clean_cost
end Bounds810
