import ErdosGraph3.ClippedBoard

/-!
# Sampling with an arbitrary upper bound on red degree

The sampling law is proportional to a bounded row on the unused sites.
There is no need for pointwise estimates on the local mass of a row.
Only the trivial bound D M is used here.
-/

noncomputable section
namespace Bounds567.Packing.Clipped
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type*} {B : Finset V} {G : SimpleGraph V}
  {n D k M a : ℝ} {d t : ℕ} {w u : V → ℝ} {P : Law B} {z i j : V}

structure Choice (P : Law B) (G : SimpleGraph V) (n D M : ℝ) (u : V → ℝ) : Prop where
  point : ∀ i ∈ B, P.p i * n ≤ 2 * u i
  hit : ∀ i ∈ B, P.hit G i ≤ 2*D*M/n
  safe : P.Safe G

lemma decide_law (b : Board G B n D k) (q : Margin n D k M a d t)
    (su : Sites B u M) (full : 3*n/4 ≤ mass B u)
    (U : Finset V) (sz : #U ≤ t) :
    ∃ P : Law B, Choice P G n D M u ∧ ∀ z ∈ B, 0 < P.p z → z ∉ U ∧ 0 < u z := by
  have mp := one_pos.trans q.cap
  have dp := b.dp
  have np := b.np
  have val (i : V) (hi : i ∈ B) : mass (near G B i) u ≤ D*M :=
    (mass_bound near_subset su.bound).trans
      (mul_le_mul_of_nonneg_right (b.red i hi) mp.le)
  have bal : Balanced G B n (D*M) u :=
    ⟨full,fun i hi => by linarith only [val i hi,mul_pos dp mp]⟩
  have h : Host G B n (D*M) (1+D+(D*M)^2/n) := by
    apply host_of_pairs b.size np (mul_pos dp mp) _ _ (k := D) dp.le _ _
    · intro i hi
      exact (b.red i hi).trans (le_mul_of_one_le_right dp.le q.cap.le)
    · rw [mul_add,mul_div_cancel₀ _ np.ne']
      exact le_add_of_nonneg_left (by positivity)
    · exact le_add_of_nonneg_right (by positivity)
    · intro i _ j hj _
      exact (Nat.cast_le.mpr (deg_mono G near_subset j)).trans (b.red j hj)
  have used : 4*(#U:ℝ)*M ≤ n := by
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sz) mp.le,q.sites]
  obtain ⟨P,_,part,point⟩ := sample_mass h su.bound bal U (remaining mp.le su.bound full U used)
  have hit (i : V) (hi : i ∈ B) : P.hit G i ≤ 2*D*M/n := by
    rw [le_div_iff₀ np]
    have e : P.hit G i * n ≤ 2 * mass (near G B i) u := by
      unfold Law.hit mass
      rw [Finset.sum_mul,Finset.mul_sum]
      exact sum_le_sum fun z hz => point z (near_subset hz)
    linarith only [e,val i hi]
  refine ⟨P,⟨point,hit,?_⟩,part⟩
  intro i hi
  refine (hit i hi).trans ?_
  rw [div_le_iff₀ np]
  linarith only [q.safe]

#print axioms decide_law
end Bounds567.Packing.Clipped
