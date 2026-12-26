import ErdosGraph3.SchutteLevels
import Mathlib.Data.Finset.Powerset

/-!
# Cross-level counting for Schütte's tournament problem

The starting inequality is the cross-level lemma in V. Mukunda,
"Improved lower bounds for Schütte's tournament problem", 25 November 2026.
We count the k-subsets of a common predecessor set together with a
common predecessor of their own. All bounds are inequalities on naturals.
-/

namespace Bounds902
open Finset
variable {V : Type*} [Fintype V] {G : V → V → Prop} {s k h l : ℕ}

/-- All k-subsets of R beaten by y form the k-th layer of the power set
of the out-neighbours of y in R. -/
private theorem blocks [DecidableEq V] [∀ x y, Decidable (G x y)] (R : Finset V) (k : ℕ) (y : V) :
    ((R.powersetCard k).filter (fun U => y ∈ preds G U)).card =
      (R.bipartiteAbove G y).card.choose k := by
  rw [← card_powersetCard]
  apply congrArg Finset.card
  ext U
  simp only [mem_filter, mem_powersetCard, mem_preds, Finset.subset_iff, mem_bipartiteAbove]
  constructor
  · rintro ⟨⟨hR, hk⟩, hw⟩
    exact ⟨fun a ha => ⟨hR ha, hw a ha⟩, hk⟩
  · rintro ⟨hR, hk⟩
    exact ⟨⟨fun a ha => (hR ha).1, hk⟩, fun a ha => (hR ha).2⟩

theorem Tournament.cross (T : Tournament G) (A : Finset V) (hA : A.card = s)
    (hk : 0 < k) (b : Level G (s+1) h) (c : Level G k l) :
    let m := (preds G A).card
    m.choose k * l ≤ (Fintype.card V - s - m) * (m-h).choose k +
                        m * (m-h-1).choose k := by
  classical
  let R := preds G A
  let X := univ \ A
  let U := R.powersetCard k
  let rel := fun t : Finset V => fun y : V => y ∈ preds G t
  have rx : R ⊆ X := fun y hy => mem_sdiff.mpr ⟨mem_univ y, T.outside hy⟩
  have ca : X.card = Fintype.card V - s := by
    rw [show X = univ \ A from rfl, card_sdiff_of_subset (subset_univ _), card_univ, hA]
  have lo : ∀ t ∈ U, l ≤ (X.bipartiteAbove rel t).card := by
    intro t ht
    obtain ⟨htR,tc⟩ := mem_powersetCard.mp ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < t.card by omega)
    apply (c t tc).trans
    apply card_le_card
    intro y hy
    have ny : y ∉ A := fun ya =>
      T.asymm (mem_preds.mp hy x hx) (mem_preds.mp (htR hx) y ya)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y,ny⟩,hy⟩
  have down : ∀ y ∈ X, h ≤ (R.bipartiteBelow G y).card := by
    intro y hy
    have nd := (mem_sdiff.mp hy).2
    have le := b (insert y A) (by rw [card_insert_of_notMem nd, hA])
    rw [preds_insert (G := G) A y] at le
    exact le
  have out : ∀ y ∈ X, (R.bipartiteAbove G y).card ≤ R.card-h := by
    intro y hy
    have sub : R.bipartiteAbove G y ⊆ R \ R.bipartiteBelow G y := by
      intro x hx
      obtain ⟨hxr,hyx⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxr, fun he => T.asymm hyx (mem_filter.mp he).2⟩
    apply (card_le_card sub).trans
    rw [card_sdiff_of_subset (show R.bipartiteBelow G y ⊆ R from filter_subset _ _)]
    exact Nat.sub_le_sub_left (down y hy) _
  have inside : ∀ y ∈ R, (R.bipartiteAbove G y).card ≤ R.card-h-1 := by
    intro y hy
    have deg := T.degrees hy
    have lb := down y (rx hy)
    omega
  have refineCount : ∀ y : V, (U.bipartiteBelow rel y).card =
      (R.bipartiteAbove G y).card.choose k := by
    intro y
    exact blocks (G := G) R k y
  change R.card.choose k * l ≤ (Fintype.card V-s-R.card)*(R.card-h).choose k +
    R.card*(R.card-h-1).choose k
  calc
    _ = ∑ _t ∈ U, l := by simp [U,card_powersetCard]
    _ ≤ ∑ t ∈ U, (X.bipartiteAbove rel t).card := sum_le_sum lo
    _ = ∑ y ∈ X, (U.bipartiteBelow rel y).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow rel
    _ = (∑ y ∈ X \ R, (U.bipartiteBelow rel y).card) +
        ∑ y ∈ R, (U.bipartiteBelow rel y).card := by rw [sum_sdiff rx]
    _ ≤ (∑ _y ∈ X \ R, (R.card-h).choose k) + ∑ _y ∈ R, (R.card-h-1).choose k := by
      apply Nat.add_le_add
      · refine sum_le_sum fun y hy => ?_
        rw [refineCount]
        exact Nat.choose_le_choose _ (out y (mem_sdiff.mp hy).1)
      · refine sum_le_sum fun y hy => ?_
        rw [refineCount]
        exact Nat.choose_le_choose _ (inside y hy)
    _ = _ := by simp [card_sdiff_of_subset rx, ca]

end Bounds902
