import ErdosGraph3.LocalMooreToggle

/-!
# Preserving the common-neighbour bound

Only one old pair gains a common neighbour. The alternating
construction keeps the initial codegree of this pair at most one.
-/

noncomputable section
namespace Bounds667.Moore
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg backward deg_add)
open Bounds552 (Thin)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S A B T L P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

lemma none_two (G : SimpleGraph V) (S : Finset (Option V)) (x y : V) :
    #(near (add G {x,y}) S none) < 3 := by
  have h : near (add G {x,y}) S none ⊆ {some x,some y} := by
    rintro (_|z) i
    · exact (show False from (mem_near.mp i).2).elim
    have j : z ∈ ({x,y} : Finset V) := (mem_near.mp i).2
    simpa using j
  exact lt_of_le_of_lt (card_le_card h) (by
    have u := card_insert_le (some x) ({some y} : Finset (Option V))
    rw [card_singleton] at u
    omega)

theorem Toggle.cap [Fintype V] (f : Toggle G x y z) (h : Pair.Cap G 3) :
    Pair.Cap (add G {x,y}) 3 := by
  let _ : DecidableEq (Option V) := fun a b => Classical.propDecidable (a=b)
  rintro (_|u) (_|v) e S
  · exact (e rfl).elim
  · exact lt_of_le_of_lt (card_le_card inter_subset_left) (none_two G S x y)
  · exact lt_of_le_of_lt (card_le_card inter_subset_right) (none_two G S x y)
  have a : u ≠ v := fun w => e (congrArg some w)
  let K := near (add G {x,y}) S (some u) ∩ near (add G {x,y}) S (some v)
  have b : K.erase none ⊆ (near G univ u ∩ near G univ v).image some := by
    rintro (_|w) i
    · exact ((mem_erase.mp i).1 rfl).elim
    obtain ⟨j,k⟩ := mem_inter.mp (mem_erase.mp i).2
    exact mem_image.mpr ⟨w,mem_inter.mpr ⟨mem_near.mpr ⟨mem_univ _,(mem_near.mp j).2⟩,
      mem_near.mpr ⟨mem_univ _,(mem_near.mp k).2⟩⟩,rfl⟩
  have l := (card_le_card b).trans card_image_le
  change #K < 3
  by_cases i : none ∈ K
  · obtain ⟨j,k⟩ := mem_inter.mp i
    have s := f.pair (mem_near.mp j).2 (mem_near.mp k).2 a univ
    rw [card_erase_of_mem i] at l
    omega
  rw [erase_eq_of_notMem i] at l
  exact lt_of_le_of_lt l (h a univ)
#print axioms none_two
#print axioms Toggle.cap
end Bounds667.Moore
