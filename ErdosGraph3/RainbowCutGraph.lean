import ErdosGraph3.RainbowCutHalf
import ErdosGraph3.RainbowSquareClean

/-!
# Returning to arbitrary rainbow graph colourings

Deleting all repeated incidences changes every rectangle
by a uniformly small amount. We may use more colours
than vertices, with the error measured at the palette scale.
-/

noncomputable section
namespace Bounds810.Cuts
open Finset SimpleGraph Filter
open scoped Classical

variable {V K : Type*} {G : SimpleGraph V} {c : V → V → K}
  {a b d x y z w : V} {i j : K} {n : ℕ}

variable [Fintype V]

variable {A B : Finset V} {ε δ : ℝ}

lemma rectangle_cost (G : SimpleGraph V) (c : V → V → K) (A B : Finset V) :
    weight G.Adj A B ≤ weight (clean G c).Adj A B + 2*(#(bad G c):ℝ) := by
  have h : cells G.Adj A B ⊆
      cells (clean G c).Adj A B ∪ bad G c ∪ (bad G c).image Prod.swap := by
    rintro ⟨x,y⟩ p
    obtain ⟨hx,hy,a⟩ := mem_cells.mp p
    by_cases t : next G c x y = y
    · by_cases u : next G c y x = x
      · exact mem_union_left _ (mem_union_left _ (mem_cells.mpr
          ⟨hx,hy,a,t,u⟩))
      exact mem_union_right _ (mem_image.mpr ⟨(y,x),
        mem_filter.mpr ⟨mem_univ _,a.symm,u⟩,rfl⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,a,t⟩))
  have a := (card_le_card h).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_union_le ..) card_image_le))
  unfold weight
  exact_mod_cast (show #(cells G.Adj A B) ≤ #(cells (clean G c).Adj A B) +
    2*#(bad G c) by omega)

theorem rainbow_cut (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → ∀ (G : SimpleGraph (Fin n))
      (c : Fin n → Fin n → Fin m), Rainbow G c →
      ∀ A B, 2*weight G.Adj A B ≤ (#A:ℝ)*#B + ε*m^2 := by
  have e := eventually_atTop.1 (half_density (show 0 < ε/2 by positivity))
  obtain ⟨k,hk⟩ := e
  filter_upwards [eventually_ge_atTop k,removal_size (show 0 < ε/8 by positivity)]
    with n hn h
  intro m nm G c r A B
  have a := bad_bound r (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin] at a
  have s (C : Finset (Fin n)) : #C ≤ m :=
    (C.card_le_univ.trans_eq (Fintype.card_fin _)).trans nm
  have b := hk m (hn.trans nm) ((clean_rainbow r).latin (clean_proper G c)) A B (s A) (s B)
  have z : (n:ℝ)^2 ≤ (m:ℝ)^2 := by gcongr
  linarith only [a,b,rectangle_cost G c A B,mul_le_mul_of_nonneg_left z p.le]

#print axioms rectangle_cost
#print axioms rainbow_cut
end Bounds810.Cuts
