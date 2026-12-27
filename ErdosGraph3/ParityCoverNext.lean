import ErdosGraph3.ParityCoverSeed

/-!
# Tracking marked degrees and zone sizes at all levels

The number of ordered edges within the marks, the total number of
group memberships and the ordered count of apart pairs are invariant.
They determine the two correction terms in the edge recurrence.
-/

namespace Bounds1013.Parity.Cover
open Bounds1011 Finset
variable {I V : Type} (L : Cover I V) [Fintype V] [Fintype I]
  [DecidableRel L.G.Adj] [∀ i, DecidablePred (L.zone i)] [DecidableRel L.apart]

omit [DecidableRel L.G.Adj] in
theorem volume_step : L.lift.volume + L.memberships = 2*L.volume + L.pairs := by
  have h := L.tips
  simp [volume,size,Fintype.sum_sum_type,lift,region,sum_add_distrib,pairs]
  simp [volume,size] at h
  have hc := sum_comm (s := univ) (t := univ)
    (f := fun i j => if L.apart i j then (1 : ℕ) else 0)
  simp at hc
  omega

omit [DecidableRel L.apart] in
theorem degree_step (x : V) (hx : L.plain x = false) :
    L.lift.degree (L.old x) +
      (∑ y, if L.plain y = false then (if L.G.Adj x y then 1 else 0) else 0) =
        2*L.degree x + ∑ i, if L.zone i x then 1 else 0 := by
  have h := L.separate (fun y => if L.G.Adj x y then 1 else 0)
  rw [degree,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change L.degree x + ((∑ y : L.Plain, if L.G.Adj x y.val then 1 else (0 : ℕ)) +
    (∑ i, if L.plain x = false ∧ L.zone i x then 1 else 0)) + _ = _
  simp [hx,degree] at h ⊢
  omega

omit [DecidableRel L.apart] in
theorem inc_step : L.lift.inc + L.internal = 2*L.inc + L.memberships := by
  rw [inc,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [show ∀ x : V, L.lift.plain (.inl x) = L.plain x from fun _ => rfl,
    show ∀ y : L.Plain, L.lift.plain (.inr (.inl y)) = true from fun _ => rfl,
    show ∀ i : I, L.lift.plain (.inr (.inr i)) = true from fun _ => rfl,
    reduceCtorEq, if_false, sum_const_zero, add_zero]
  rw [inc,internal,memberships,Finset.mul_sum]
  have h := sum_comm (s := univ) (t := univ)
    (f := fun i (x : V) => if L.plain x = false then
      (if L.zone i x then (1 : ℕ) else 0) else 0)
  rw [h,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hx : L.plain x = false
  · simpa [hx] using L.degree_step x hx
  · simp [hx]

omit [DecidableRel L.apart] in
theorem internal_step : L.lift.internal = L.internal := by
  simp [internal,Fintype.sum_sum_type,lift,graph,link,label]
  rfl

omit [DecidableRel L.G.Adj] in
theorem memberships_step : L.lift.memberships = L.memberships := by
  simp [memberships,Fintype.sum_sum_type,lift,region,label]
  rfl

omit [DecidableRel L.G.Adj] [∀ i, DecidablePred (L.zone i)] [Fintype V] in
theorem pairs_step : L.lift.pairs = L.pairs := rfl

#print axioms inc_step
#print axioms volume_step
end Bounds1013.Parity.Cover
