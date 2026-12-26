import ErdosGraph3.RainbowBans
import ErdosGraph3.RainbowBiclique

/-!
# Resilience of balanced rainbow bicliques

To destroy every copy one may forbid a different set of middle vertices
for every ordered pair of poles. The deficit in the agreement inequality
gives a lower bound on the total number of such bans.

For m=8 and agreement at most 2d the mean number of bans is at least
(2d-47)/16. Thus we can fix a single pair that works for every set of
at most u forbidden vertices if d >= 8u+24.
-/

noncomputable section
namespace Bounds811
open Finset
open scoped Classical
variable {A V : Type*} [Fintype V] [Fintype A] [Nonempty V] {c : V → V → A} {d u : ℕ}

theorem deletion_square (h : Balanced c d)
    (he : Even (Fintype.card A)) (hm : 2 < Fintype.card A)
    (U : V → V → Finset V) (no : ∀ x y, ¬ Avoiding c x y (U x y)) :
    ((Fintype.card A:ℝ)-2)*Fintype.card V*Fintype.card A*d^2*
        (2*d-((Fintype.card A:ℝ)-1)) ≤
      ((Fintype.card A:ℝ)-3)*offsum (fun x y => T c x y ^ 2) +
        2*Fintype.card A*d*offsum (fun x y => (#(U x y):ℝ)) := by
  have b := offsum_mono (fun x y ne => banned_bound h he hm ne (no x y))
  rw [h.off_const,offsum_add,offsum_add,offsum_add,offsum_mul,offsum_mul,
    offsum_mul,offsum_mul,h.off_credit,h.off_T] at b
  linarith only [b]

theorem deletion_bound (h : Balanced c d) (hd : 0 < d)
    (he : Even (Fintype.card A)) (hm : 3 < Fintype.card A)
    {K : ℝ} (cap : ∀ x y, x ≠ y → T c x y ≤ K)
    (U : V → V → Finset V) (no : ∀ x y, ¬ Avoiding c x y (U x y)) :
    (Fintype.card V:ℝ)*Fintype.card A*d*
      (((Fintype.card A:ℝ)-2)*(2*d-((Fintype.card A:ℝ)-1))-((Fintype.card A:ℝ)-3)*K)
      ≤ 2*Fintype.card A*offsum (fun x y => (#(U x y):ℝ)) := by
  have a : offsum (fun x y => T c x y ^ 2) ≤ K*offsum (T c) := by
    rw [← offsum_mul]
    refine offsum_mono fun x y ne => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (cap x y ne) (by unfold T; positivity)
  rw [h.off_T] at a
  have p : 0 ≤ (Fintype.card A:ℝ)-3 := sub_nonneg.mpr (by exact_mod_cast hm.le)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < d)
  linarith only [deletion_square h he (by omega) U no,mul_le_mul_of_nonneg_left a p]

def StrongPair (c : V → V → A) (u : ℕ) (x y : V) : Prop :=
  ∀ U : Finset V, #U ≤ u → Avoiding c x y U

theorem resilient_biclique (h : Balanced c d) (hd : 0 < d)
    (he : Even (Fintype.card A)) (hm : 3 < Fintype.card A)
    {K : ℝ} (cap : ∀ x y, x ≠ y → T c x y ≤ K)
    (room : ((Fintype.card A:ℝ)-3)*K+2*Fintype.card A*u <
      ((Fintype.card A:ℝ)-2)*(2*d-((Fintype.card A:ℝ)-1))) :
    ∃ x y, StrongPair c u x y := by
  by_contra no
  unfold StrongPair at no
  push Not at no
  choose U small fail using no
  have upper : offsum (fun x y => (#(U x y):ℝ)) ≤
      offsum (fun _ _ : V => (u:ℝ)) := offsum_mono fun x y _ => Nat.cast_le.mpr (small x y)
  rw [h.off_const] at upper
  have pos : 0 < (Fintype.card V:ℝ)*Fintype.card A*d := by positivity
  have pm : 0 < (Fintype.card A:ℝ) := by positivity
  linarith only [deletion_bound h hd he hm cap U fail,
    mul_lt_mul_of_pos_left room pos,mul_le_mul_of_nonneg_left upper pm.le]

theorem resilient_K24 (h : Balanced c d) (m : Fintype.card A = 8)
    (hd : 8*u+24 ≤ d) (small : ∀ x y, x ≠ y → agreement c x y ≤ 2*d) :
    ∃ x y, StrongPair c u x y := by
  have a : ∀ x y, x ≠ y → T c x y ≤ 2*(d:ℝ)+1 := by
    intro x y ne
    exact add_le_add_left (by exact_mod_cast small x y ne) _
  refine resilient_biclique h (by omega) (by rw [m]; decide) (by omega) a ?_
  have l : 8*(u:ℝ)+24 ≤ d := by exact_mod_cast hd
  rw [m]
  push_cast
  linarith only [l]

#print axioms deletion_bound
#print axioms resilient_K24
end Bounds811
