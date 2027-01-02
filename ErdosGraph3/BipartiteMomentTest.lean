import ErdosGraph3.BipartiteMomentStars

/-!
# An integral test for every complete bipartite target

Put m = n−1. The necessary product inequality for avoiding
a monochromatic copy keeps the full falling factorial on
the right. Its strict reverse certifies a forcing order.
-/

noncomputable section
namespace Bounds558.Moment
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {n k r t s a b m j p q d : ℕ}
  {f : Fin k → ℕ}

theorem test (a : 1 ≤ k) (h : ¬ Forces k (s+1) (t+1) (m+1)) :
    spaced m k (s+1) ≤ t*k^(s+1)*m.descFactorial s := by
  unfold Forces at h
  obtain ⟨C,g₀⟩ := not_forall.mp h
  have g := not_exists.mp g₀
  let f := fun (x : Fin (m+1)) (i : Fin k) => (C.labelGraph i).degree x
  have l (x) : ∑ i, f x i = m := Nat.add_right_cancel (Extremal.labels_at C x)
  have w := sum_le_sum (s := univ) (fun x _ => average (l x) (s+1))
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← Finset.mul_sum] at w
  have j : ∑ x, mass (f x) (s+1) ≤ k*((m+1)*m.descFactorial s*t) := by
    have b := sum_le_sum (s := univ) (fun i _ => stars (g i))
    rw [sum_comm,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,Fintype.card_fin,
      Nat.succ_descFactorial_succ] at b
    exact b
  have y := w.trans (Nat.mul_le_mul_left _ j)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (m+1)*k by positivity)
  linarith only [y]

theorem force (a : 1 ≤ k) (h : t*k^(s+1)*m.descFactorial s < spaced m k (s+1)) :
    Forces k (s+1) (t+1) (m+1) :=
  Classical.byContradiction fun z => h.not_ge (test a z)

#print axioms test
#print axioms force
end Bounds558.Moment
