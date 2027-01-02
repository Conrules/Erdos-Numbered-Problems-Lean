import ErdosGraph3.LocalIncrementsRegions

/-!
# Combining triangular thresholds with divisor comparisons

In the lower part of the range use the linear count up to
exponent one half. Each proper divisor of p−1 supplies a
further strict step beyond that range.
-/

noncomputable section
namespace Bounds667.Increments
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Propagation (saving sigma positive converges)
open Sphere (steps)
open scoped Topology

def middle (p : ℕ) := (p-2).choose 2 + 1

lemma difference (l : 4 ≤ p) : Sphere.endpoint p = middle p + (p-2) := by
  have t := Sphere.pairs (show 1 ≤ p-1 by omega)
  rw [show p-1-1 = p-2 by omega] at t
  unfold middle Sphere.endpoint
  omega

theorem early (l : 4 ≤ p) :
    p-3 ≤ #((steps p).filter (· < middle p)) := by
  have s := difference l
  have a : 1 ≤ middle p := by unfold middle;omega
  have b := regional (by omega : 2 ≤ p) le_rfl a (by omega : p-2 < p)
    (Nat.lt_succ_self _)
  have f : rises (c p) 1 (middle p) ⊆ (steps p).filter (· < middle p) := by
    intro q i
    obtain ⟨u,v⟩ := mem_filter.mp i
    obtain ⟨g,w⟩ := mem_Ico.mp u
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨g,by omega⟩,v⟩,w⟩
  exact le_trans (by omega) (card_le_card f)

theorem late (l : 4 ≤ p) :
    #((p-1).divisors.erase (p-1)) ≤ #((steps p).filter (¬ · < middle p)) := by
  apply card_le_card_of_injOn (Sphere.before p)
  · intro t i
    obtain ⟨v,j⟩ := mem_erase.mp i
    have d := (Nat.mem_divisors.mp j).1
    obtain ⟨b,w,h⟩ := Sphere.divisor l d
    have k := Nat.le_of_dvd (by omega) d
    have s := difference l
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨b,w⟩,h⟩,by unfold Sphere.before;omega⟩
  intro t i u j h
  have a := (Sphere.divisor l (Nat.mem_divisors.mp (mem_erase.mp i).2).1).1
  have b := (Sphere.divisor l (Nat.mem_divisors.mp (mem_erase.mp j).2).1).1
  unfold Sphere.before at a b h
  omega

theorem combined (l : 4 ≤ p) :
    p-4 + #(p-1).divisors ≤ #(steps p) := by
  have a := early l
  have b := late l
  have d : p-1 ∈ (p-1).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have j := card_erase_add_one d
  rw [← card_filter_add_card_filter_not (s := steps p) (fun q => q < middle p)]
  omega

#print axioms difference
#print axioms early
#print axioms late
#print axioms combined
end Bounds667.Increments
