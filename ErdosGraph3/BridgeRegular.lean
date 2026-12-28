import ErdosGraph3.OverlapLinear

/-!
# Preserving many vertices of comparable red degree

Maximize the order minus twice a price times the maximum degree.
Deleting vertices above half the maximum cannot improve this quantity.
The vertices kept for the pair dichotomy thus number at least the price
times the new maximum. Their degrees are measured in the larger set.
-/

noncomputable section
namespace Bounds567.Packing
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {B U I S : Finset V} {T A : Finset W} {x z : V} {N D F d : ℕ}

def peak (G : SimpleGraph V) (U : Finset V) := U.sup (deg G U)

lemma le_peak (G : SimpleGraph V) (v : V) (hv : v ∈ S) : deg G S v ≤ peak G S :=
  Finset.le_sup (f := deg G S) hv

lemma regularize {p : ℝ} (pp : 0 < p) (sz : 3*N ≤ 4*#U)
    (red : ∀ y ∈ U, deg G U y ≤ D) (price : 8*p*D ≤ N) :
    ∃ S ⊆ U, N ≤ 2 * #S ∧ ∃ F : ℕ, (∀ y ∈ S, deg G S y ≤ F) ∧
      ∃ B ⊆ S, p*F ≤ #B ∧ ∀ x ∈ B, F ≤ 2 * deg G S x := by
  let value (S : Finset V) : ℝ := #S - 2*p*peak G S
  have u : U ∈ U.powerset := mem_powerset.mpr Subset.rfl
  obtain ⟨S,hs,opt⟩ := exists_max_image U.powerset value ⟨_,u⟩
  have sub := mem_powerset.mp hs
  have up : peak G U ≤ D := Finset.sup_le red
  have large : N ≤ 2 * #S := by
    have e := opt U u
    unfold value at e
    have z : 3*(N:ℝ) ≤ 4*(#U:ℝ) := by exact_mod_cast sz
    have b : (N:ℝ) ≤ 2*(#S:ℝ) := by
      linarith only [z,e,price,mul_le_mul_of_nonneg_left (Nat.cast_le.mpr up) pp.le,
        mul_nonneg pp.le (Nat.cast_nonneg (α := ℝ) (peak G S))]
    exact_mod_cast b
  let F := peak G S
  let B := S.filter (fun x => F ≤ 2 * deg G S x)
  let L := S \ B
  have b : B ⊆ S := filter_subset _ _
  have l : L ⊆ S := sdiff_subset
  have bound : peak G L ≤ F/2 := by
    apply Finset.sup_le
    intro y hy
    have a := deg_mono G l y
    have e : ¬ F ≤ 2 * deg G S y := fun g =>
      (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨l hy,g⟩)
    omega
  have c : #L + #B = #S := by
    unfold L
    rw [card_sdiff_of_subset b]
    exact Nat.sub_add_cancel (card_le_card b)
  have e := opt L (mem_powerset.mpr (l.trans sub))
  have q : 2*(peak G L:ℝ) ≤ F := by exact_mod_cast (show 2 * peak G L ≤ F by omega)
  have a : (#L:ℝ) + #B = #S := by exact_mod_cast c
  refine ⟨S,sub,large,F,le_peak G,B,b,?_,fun _ hx => (mem_filter.mp hx).2⟩
  change (#L:ℝ) - 2*p*peak G L ≤ #S - 2*p*F at e
  linarith only [a,e,mul_le_mul_of_nonneg_left q pp.le]

#print axioms regularize
end Bounds567.Packing
