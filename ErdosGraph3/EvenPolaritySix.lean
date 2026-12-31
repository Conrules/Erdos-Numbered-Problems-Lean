import ErdosGraph3.EvenPolarityLabels

/-!
# A palette of q² colours for all crossing pairs

Assume that a field homomorphism σ squares to Frobenius in
characteristic two. Applying σ to the reversed edge equation
gives the second parabola incidence. Only the edges within
each first-coordinate class still need colours.
-/

noncomputable section
namespace Bounds555
open Finset SimpleGraph Function Bounds572
open scoped Classical

namespace Suzuki
open Bounds572.Parabola

variable {F : Type} [Field F] {σ : F →+* F} {x y : F × F × F} {c : F × F}

lemma incident (s : ∀ t, σ (σ t) = t^2) (h : x.1 ≠ y.1) (g : shade σ x y = c) :
    label (row σ c x) (col σ c y).1 = (col σ c y).2 := by
  have b := relation g
  have a := congrArg σ (relation ((symmetric h.symm).trans g))
  simp only [map_add,map_mul,s] at a
  simp only [label,first,second,row,col,Prod.mk.injEq,map_add]
  constructor
  · linear_combination b
  linear_combination a

theorem across (s : ∀ t, σ (σ t) = t^2) : Across 3 Prod.fst (shade σ) :=
  pack_across (by decide) (incidence_flat (by decide) reduced)
    (row σ) (col σ) (row_inj σ) (col_inj σ)
    (fun _ _ e => symmetric e) (fun _ _ _ e v => incident s e v)

theorem step [Fintype F] (s : ∀ t, σ (σ t) = t^2)
    {q k : ℕ} (e : Fintype.card F = q) (w : Admits 3 (q^2) k) :
    Admits 3 (q^3) (q^2+k) := by
  have j : Fintype.card (F × F) = q^2 := by rw [Fintype.card_prod,e,pow_two]
  have b := (across s).product (k := k) (by rwa [j])
  rwa [j,e,show q*q^2=q^3 by ring] at b

end Suzuki
#print axioms Suzuki.incident
#print axioms Suzuki.across
#print axioms Suzuki.step
end Bounds555
