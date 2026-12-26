import ErdosGraph3.SchutteInputs

/-!
# Reading quantitative bounds off a branch

The inner sample uses the part left after excluding the child. Earlier
samples use their full parent pool. The nonnegative log cost is always
rounded upwards.
-/

noncomputable section
namespace Bounds902.Sample
open Real Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : V → V → Prop}
    {n k : ℕ} {R U : Finset V} {us : List (Finset V)}

theorem Selector.uncons (F : Selector G n) (path : F.Paths (k+1) R us) :
    ∃ u vs, us = u::vs ∧ u ∈ R.powersetCard n ∧ F.Paths k (F.next R u) vs := by
  cases us with
  | nil => exact path.elim
  | cons u vs => exact ⟨u,vs,rfl,path⟩

omit [Fintype V] in
theorem between (hu : U ∈ R.powersetCard n) (M : Finset V) :
    0 ≤ ((U ∩ M).card:ℝ) ∧ ((U ∩ M).card:ℝ) ≤ n := by
  exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr
    ((card_le_card inter_subset_left).trans (mem_powersetCard.mp hu).2.le)⟩

omit [Fintype V] [DecidableEq V] in
theorem points {a b l t : ℝ} (hl : Endpoint a b l) (ht : Endpoint a b t)
    (ht' : t ≤ 999) (hn : 1000000000000 ≤ n)
    (lo : l*n ≤ (R.card:ℝ)) (hi : (R.card:ℝ) ≤ t*n) :
    a*(R.card:ℝ) + (b-0.00000000005)*n ≤ log (size n R) :=
  chord hl ht ht' hn lo hi

theorem Selector.observe (F : Selector G n) {a b c d : ℝ}
    (p : Price a b) (q : Price c d) (j : Finset V) (hu : U ∈ R.powersetCard n) :
    Charge (ratio n R R (splitRate (preds G {F.pick j}) p.rate q.rate) U)
      (log (size n R) - fee n R.card (F.next R j).card (F.next U j).card a b c d) :=
  split_charge p q _ hu (mem_powersetCard.mp hu).1

theorem Selector.exclude (F : Selector G n) {a b c d : ℝ}
    (p : Price a b) (q : Price c d) (j : Finset V) (hu : U ∈ R.powersetCard n) :
    Charge (ratio n R (R \ F.next R U) (splitRate (preds G {F.pick j}) p.rate q.rate) U)
      (log (size n R) - fee n ((R.card:ℝ)-(F.next R U).card)
        (((F.next R j).card:ℝ)-(F.next (F.next R U) j).card) (F.next U j).card a b c d) :=
  F.inner p q _ hu

theorem Selector.step (F : Selector G n) (pool : Pool G n (k+1) R) (U : Finset V) :
    Pool G n k (F.next R U) :=
  pool.down _

theorem Selector.box (F : Selector G n) (hu : U ∈ R.powersetCard n) (j : Finset V) :
    0 ≤ ((F.next U j).card:ℝ) ∧ ((F.next U j).card:ℝ) ≤ n :=
  between hu _

end Bounds902.Sample
