import ErdosGraph3.RadoStronger
import ErdosGraph3.RadoQuarterStep
import ErdosGraph3.RadoMean

/-!
# Averaging the coupled cuts

The local inequality charges a quadratic amount for the root's
shortfall. Upon summing, each removed vertex contributes its
shortfall d times for neighbouring roots and once more for itself.
With d = 2(k+1) - b this gives a saving of b^2 in the sum.
-/

noncomputable section
namespace Bounds112
open Finset Quarter
open scoped Classical
variable {V : Type} {G : V → V → Prop} {s : Finset V} {k : ℕ}

theorem Limited.delete_bill (h : Limited G (k+1) s) {x : V} (hx : x ∈ s) :
    deficit G (k+1) s + 2* #s + 2*shortfall G (k+1) s x +
      edges G (leftOver G x s) (rim G x s) ≤
    deficit G k (leftOver G x s) + 4*(k+1)+2 + 4* #(leftOver G x s) +
      ∑ y ∈ s \ leftOver G x s, shortfall G (k+1) s y := by
  let t := leftOver G x s
  have pt : (∑ y ∈ s \ t, shortfall G (k+1) s y) +
      ∑ y ∈ t, shortfall G (k+1) s y = deficit G (k+1) s :=
    (sum_sdiff (left_sub G x s)).trans h.total
  have mono : edges G t (rim G x s) + edges G t t ≤ edges G t s := by
    dsimp only [t]
    rw [← edges_union G (rim_disjoint G x s),rim_left]
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ (erase_subset ..))
  linarith only [pt,mono,h.partial_deficit t,(h.left hx).deficit_sum,
    h.shortfall_add x,left_card G hx]

theorem Limited.local_charge (h : Limited G (k+1) s) (ih : Prior G (k+1))
    {x : V} (hx : x ∈ s) :
    (deficit G (k+1) s : ℝ) + (W k+2) * #s ≤
    fixed k + (rate k - (2*((k : ℝ)+1)+1))*shortfall G (k+1) s x +
      0.05*(shortfall G (k+1) s x : ℝ)^2 +
      (↑(∑ y ∈ s \ leftOver G x s, shortfall G (k+1) s y) : ℝ) := by
  let b := shortfall G (k+1) s x
  let t := leftOver G x s
  have r : (deficit G (k+1) s : ℝ) + 2 * #s + 2*b + edges G t (rim G x s) ≤
      (deficit G k t : ℝ) + 4*(k+1)+2 + 4* #t +
      (↑(∑ y ∈ s \ t, shortfall G (k+1) s y) : ℝ) := by
    exact_mod_cast h.delete_bill hx
  have a : (#t : ℝ) + 2*(k+1)+1 = (#s : ℝ) + b := by
    have eq : #t + 2*(k+1)+1 = #s + b := by
      have f : degree G x s + b = 2*(k+1) := h.shortfall_add x
      have := left_card G hx
      unfold t
      omega
    exact_mod_cast eq
  have q := h.refined_pair ih hx
  have e := ih k (Nat.lt_succ_self _) t (h.left hx)
  unfold Estimate at e
  unfold charge at q
  unfold fixed rate
  linarith only [r,e,q,congrArg (fun n => W k*n) a]

theorem Limited.coupled_moment (h : Limited G (k+1) s) (ih : Prior G (k+1)) :
    (#s : ℝ) * ((deficit G (k+1) s : ℝ) + (W k+2)* #s) +
      0.95*(∑ x ∈ s, (shortfall G (k+1) s x : ℝ)^2) ≤
    (#s : ℝ) * fixed k + rate k * deficit G (k+1) s := by
  let b := shortfall G (k+1) s
  let z := fun x => ∑ y ∈ s \ leftOver G x s, b y
  have r := sum_le_sum (s := s) fun _ hx => h.local_charge ih hx
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_const,nsmul_eq_mul,← mul_sum,← mul_sum] at r
  have e : (∑ x ∈ s, (b x : ℝ)) = deficit G (k+1) s := by
    exact_mod_cast h.total
  have d : (∑ x ∈ s, (z x : ℝ)) + (∑ x ∈ s, (b x : ℝ)^2) =
      (2*((k : ℝ)+1)+1)*(deficit G (k+1) s : ℝ) := by
    exact_mod_cast h.second_moment
  dsimp only [b,z] at d e
  rw [e] at r
  linarith only [d,r]

theorem Limited.coupled_induction (h : Limited G (k+1) s) (ih : Prior G (k+1)) (hs : 0 < #s) :
    Estimate G (k+1) s := by
  have pos : 0 < (#s : ℝ) := by exact_mod_cast hs
  let a := (deficit G (k+1) s : ℝ) / #s
  have e : (deficit G (k+1) s : ℝ) = a * #s := (div_mul_cancel₀ _ pos.ne').symm
  unfold Estimate
  rw [e,Nat.cast_succ]
  apply Quarter.step (by positivity) (div_nonneg (Nat.cast_nonneg _) pos.le)
  apply le_of_mul_le_mul_left _ pos
  have r := h.coupled_moment ih
  rw [e] at r
  linarith only [r,h.variance e]

#print axioms Limited.coupled_induction
end Bounds112
