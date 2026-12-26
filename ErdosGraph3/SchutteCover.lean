import ErdosGraph3.SchutteLevels
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting extensions one point at a time (Erdős 902)

This is the finite covering method of Z. Patel, "Counting one opponent at
a time", December 2026, following V. Mukunda's cross-level counting lemma.
The formulation below permits deleting a specified predecessor before
counting. It keeps track of the cost of predecessors internal to R.
-/

namespace Bounds902
open Finset
variable {V : Type*} [Fintype V] {G : V → V → Prop}
  {s h j b l : ℕ} {A R : Finset V}

/-- Each j-subset of R has at least l common predecessors in the full tournament. -/
def Local (G : V → V → Prop) (R : Finset V) (j l : ℕ) : Prop :=
  ∀ U ⊆ R, U.card = j → l ≤ (preds G U).card

theorem Tournament.capacity (T : Tournament G) [DecidableEq V] [∀ x y, Decidable (G x y)]
    (hs : A.card = s) (hr : R = preds G A) (next : Level G (s+1) h)
    {y : V} (hy : y ∉ A) :
    (R.bipartiteAbove G y).card + h + (if y ∈ R then 1 else 0) ≤ R.card := by
  classical
  have down := next (insert y A) (by rw [card_insert_of_notMem hy,hs])
  rw [preds_insert (G := G) A y, ← hr] at down
  by_cases inR : y ∈ R
  · rw [if_pos inR]
    have deg := T.degrees inR
    omega
  · rw [if_neg inR]
    have sub : R.bipartiteAbove G y ⊆ R \ R.bipartiteBelow G y := by
      intro x hx
      obtain ⟨hxr,hyx⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxr, fun he => T.asymm hyx (mem_filter.mp he).2⟩
    have hi := card_le_card sub
    have le : R.bipartiteBelow G y ⊆ R := filter_subset _ _
    rw [card_sdiff_of_subset le] at hi
    have low := card_le_card le
    omega

/-- X can be the common predecessor set of U or an arbitrary subfamily.
The extra intersection term accounts for the missing self-arcs in R. -/
theorem Tournament.charge (T : Tournament G) [DecidableEq V] [∀ x y, Decidable (G x y)]
    (hs : A.card = s) (hr : R = preds G A) (next : Level G (s+1) h)
    {U X : Finset V} (hu : U ⊆ R) (hj : U.card = j) (pos : 0 < j)
    (hx : X ⊆ preds G U)
    (demand : ∀ x ∈ R \ U, l ≤ (X.bipartiteBelow G x).card) :
    (R.card-j)*l + (X ∩ R).card ≤ X.card*(R.card-h-j) := by
  classical
  have point : ∀ y ∈ X,
      ((R \ U).bipartiteAbove G y).card + (if y ∈ R then 1 else 0) ≤ R.card-h-j := by
    intro y hy
    have wins := mem_preds.mp (hx hy)
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < U.card by omega)
    have ny : y ∉ A := fun e => T.asymm (wins v hv) (mem_preds.mp (hr ▸ hu hv) y e)
    have cap := T.capacity hs hr next ny
    have sub : U ⊆ R.bipartiteAbove G y :=
      fun z hz => mem_filter.mpr ⟨hu hz, wins z hz⟩
    have eq : (R \ U).bipartiteAbove G y = (R.bipartiteAbove G y) \ U := by
      ext z
      simp [and_assoc, and_comm]
    rw [eq,card_sdiff_of_subset sub,hj]
    have low := card_le_card sub
    omega
  have eq : (∑ y ∈ X, if y ∈ R then 1 else 0 : ℕ) = (X ∩ R).card := by
    rw [sum_boole]
    congr 1
  calc
    _ = (∑ _x ∈ R \ U, l) + (X ∩ R).card := by simp [card_sdiff_of_subset hu,hj]
    _ ≤ (∑ x ∈ R \ U, (X.bipartiteBelow G x).card) + (X ∩ R).card :=
      Nat.add_le_add_right (sum_le_sum demand) _
    _ = ∑ y ∈ X, (((R \ U).bipartiteAbove G y).card + if y ∈ R then 1 else 0) := by
      rw [sum_add_distrib,eq,sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G]
    _ ≤ ∑ _y ∈ X, (R.card-h-j) := sum_le_sum point
    _ = _ := by simp

theorem Tournament.internal (T : Tournament G) [DecidableEq V]
    (hs : A.card = s) (hr : R = preds G A)
    {U : Finset V} (hu : U ⊆ R) (hj : U.card = j) (inside : Level G (s+j) b) :
    b ≤ (preds G U ∩ R).card := by
  have hd : Disjoint A U := by
    exact disjoint_left.mpr fun _ ha h => T.outside (hr ▸ hu h) ha
  have eq : preds G (A ∪ U) = preds G U ∩ R := by
    ext y
    rw [hr]
    simp [forall_and, or_imp, and_comm]
  rw [← eq]
  exact inside _ (by rw [card_union_of_disjoint hd,hs,hj])

theorem Tournament.local_step (T : Tournament G) (hs : A.card = s)
    (hr : R = preds G A) (next : Level G (s+1) h)
    (pos : 0 < j) (inside : Level G (s+j) b) (prior : Local G R (j+1) l)
    {U : Finset V} (hu : U ⊆ R) (hj : U.card = j) :
    (R.card-j)*l + b ≤ (preds G U).card*(R.card-h-j) := by
  classical
  have hi := T.internal hs hr hu hj inside
  apply (Nat.add_le_add_left hi _).trans
  apply T.charge hs hr next hu hj pos (Subset.refl _)
  intro x hx
  obtain ⟨xr,xu⟩ := mem_sdiff.mp hx
  have h' := prior (insert x U) (insert_subset xr hu) (by rw [card_insert_of_notMem xu,hj])
  rw [preds_insert (G := G) U x] at h'
  exact h'

omit [Fintype V] in
theorem Tournament.arc_sum (T : Tournament G) [∀ x y, Decidable (G x y)] (R : Finset V) :
    2 * (∑ y ∈ R, (R.bipartiteAbove G y).card) = R.card*(R.card-1) := by
  let g := fun y => (R.bipartiteAbove G y).card
  let f := fun y => (R.bipartiteBelow G y).card
  have eq : ∀ y ∈ R, g y + f y = R.card - 1 := by
    intro y hy
    have hw := T.degrees hy
    unfold f g
    omega
  have e : (∑ y ∈ R, g y) = ∑ y ∈ R, f y :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G
  change 2 * (∑ y ∈ R, g y) = _
  rw [two_mul]
  calc
    _ = (∑ y ∈ R, g y) + (∑ y ∈ R, f y) := congrArg ((∑ y ∈ R, g y) + ·) e
    _ = ∑ _y ∈ R, (R.card-1) := by rw [← sum_add_distrib]; exact sum_congr rfl eq
    _ = _ := by simp

/-- At the last step the internal contributions count the arcs of R exactly. -/
theorem Tournament.finish (T : Tournament G)
    (hs : A.card = s) (hr : R = preds G A) (next : Level G (s+1) h)
    (prior : Local G R 1 l) :
    2 * (R.card*l) ≤ 2 * ((Fintype.card V-s-R.card)*(R.card-h)) + R.card*(R.card-1) := by
  classical
  let X := univ \ A
  have sub : R ⊆ X := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ _, T.outside (hr ▸ hx)⟩
  have bits : ∀ z ∈ R, l ≤ (X.bipartiteBelow G z).card := by
    intro z hz
    apply (prior {z} (singleton_subset_iff.mpr hz) (card_singleton z)).trans
    apply card_le_card
    intro y hy
    have hw := mem_preds.mp hy z (mem_singleton_self z)
    have out : y ∉ A := fun h => T.asymm hw (mem_preds.mp (hr ▸ hz) y h)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y,out⟩,hw⟩
  have ub : ∀ y ∈ X \ R, (R.bipartiteAbove G y).card ≤ R.card-h := by
    intro y hy
    have ny := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
    have cap := T.capacity hs hr next ny
    omega
  have count : R.card*l ≤ (Fintype.card V-s-R.card)*(R.card-h) +
                          ∑ y ∈ R, (R.bipartiteAbove G y).card := by
    have xc : X.card = Fintype.card V - s := by
      simp [X,card_sdiff_of_subset (subset_univ A),hs]
    calc
      _ = ∑ _z ∈ R, l := by simp
      _ ≤ ∑ z ∈ R, (X.bipartiteBelow G z).card := sum_le_sum bits
      _ = ∑ y ∈ X, (R.bipartiteAbove G y).card :=
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G).symm
      _ = (∑ y ∈ X \ R, (R.bipartiteAbove G y).card) +
          ∑ y ∈ R, (R.bipartiteAbove G y).card := by rw [sum_sdiff sub]
      _ ≤ (∑ _y ∈ X \ R, (R.card-h)) +
          ∑ y ∈ R, (R.bipartiteAbove G y).card := Nat.add_le_add_right (sum_le_sum ub) _
      _ = _ := by simp [card_sdiff_of_subset sub,xc]
  have twice := Nat.mul_le_mul_left 2 count
  rw [Nat.mul_add,T.arc_sum R] at twice
  exact twice

end Bounds902
