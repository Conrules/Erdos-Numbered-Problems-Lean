import ErdosGraph3.ConfigSampleFinite
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.ENat.Lattice

/-!
# Lower bound on the sparse configuration threshold

Use an infimum over natural v in the extended naturals.
At t = 2 this is the sparse configuration threshold from
Erdős 1178. For all t ≤ r, o(n^t) is impossible up to
and including v = (r−t)s+t.
-/

noncomputable section
namespace Bounds1157.Sample
open Finset Filter Bounds766
open scoped Classical

open Asymptotics
open scoped ENat

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t v : ℕ} {ε c p : ℝ}

def Vanishes (r v s t : ℕ) :=
  (fun n : ℕ => (ex n r v s:ℝ)) =o[atTop] (fun n => (n:ℝ)^t)

def threshold (r t s : ℕ) : ℕ∞ :=
  ⨅ (v : ℕ) (_ : Vanishes r v s t), (v : ℕ∞)

lemma vanishes_iff : Vanishes r v s t ↔ ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∀ᶠ n : ℕ in atTop, (ex n r v s:ℝ) ≤ ε*(n:ℝ)^t := by
  rw [Vanishes,isLittleO_iff]
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]

lemma power (h t : ℕ) (q : 2 ≤ s) (w : v ≤ h*s+t) :
    ∀ᶠ n : ℕ in atTop, constant h t s * (n:ℝ)^t ≤ (ex n (h+t) v s:ℝ) := by
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (2*(h+t))] with n i j
  obtain ⟨H,u,b,c⟩ := finite h t s i j
  exact c.trans (Nat.cast_le.mpr (le_ex u
    (fun _ m y => lt_of_le_of_lt w (b s q le_rfl m y))))

theorem necessary (q : 2 ≤ s) (i : t ≤ r) (w : Vanishes r v s t) :
    (r-t)*s+t+1 ≤ v := by
  by_contra! b
  have l := power (r-t) t q (by omega : v ≤ (r-t)*s+t)
  rw [Nat.sub_add_cancel i] at l
  have c := constant_pos (r-t) t s
  obtain ⟨n,m,z,p⟩ := (l.and ((vanishes_iff.mp w (half_pos c)).and
    (eventually_gt_atTop 0))).exists
  have a : 0 < (n:ℝ)^t := by positivity
  exact (not_lt.mpr (m.trans z)) (mul_lt_mul_of_pos_right (half_lt_self c) a)

theorem lower (q : 2 ≤ s) (i : t ≤ r) :
    (((r-t)*s+t+1 : ℕ):ℕ∞) ≤ threshold r t s := by
  refine le_iInf fun v => le_iInf fun w => ?_
  exact_mod_cast necessary q i w

lemma at_most (w : Vanishes r v s t) : threshold r t s ≤ (v : ℕ∞) :=
  iInf_le_of_le v (iInf_le _ w)

#print axioms vanishes_iff
#print axioms power
#print axioms necessary
#print axioms lower
#print axioms at_most
end Bounds1157.Sample
