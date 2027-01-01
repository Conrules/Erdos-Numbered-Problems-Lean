import ErdosGraph3.SplitTrialBound

/-!
# What a positive answer to #564 would obstruct

The conditional negative answer now requires only unbounded
segment lengths and a single selected input at each nonempty
level of each tested colouring. A positive answer forces failure
of this test throughout the large range. Neither outcome for
the open Ramsey questions is asserted here.
-/

noncomputable section
namespace Bounds562.Trial
open Finset Real Split Bounds562.Star Bounds562.Star.Screen Game.Site
open scoped Classical

open Early

variable {s i j n q C N t : ℕ}

open Filter Asymptotics Rado

def Targets (C : ℕ) : Prop :=
  ∀ S : ℕ, ∃ s ≥ S, ∃ j ≥ s, ∃ h : width C ≤ j, Target (configure (s := s) h)

theorem low_targets (z : Targets C) (c : ℝ) (a : 0 < c) (N : ℕ) :
    ∃ k ≥ N, Rado.L 3 k < c*k := by
  obtain ⟨M,b⟩ := exists_nat_gt (4*coeff C/c)
  obtain ⟨s,e,j,v,k,u⟩ := z (N+10+width C+M)
  have q : 4*coeff C < c*s := by
    rw [mul_comm c,←div_lt_iff₀ a]
    exact b.trans_le (Nat.cast_le.mpr (by omega))
  have t := mul_lt_mul_of_pos_right (small_ratio a (by omega) q)
    (show 0 < (2:ℝ)^j by positivity)
  refine ⟨2^(j+s),le_trans (by omega : N ≤ j+s) (Nat.lt_two_pow_self.le),?_⟩
  apply (fixed_bound v k u).trans_lt
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_comm ((2:ℝ)^j),←mul_assoc]
  exact t

theorem against_each {r : ℕ} (z : Targets C) (h : 3 ≤ r) :
    ¬ ((fun k => log^[r-1] (Bounds562.R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) :=
  (exceptional h).mpr (low_targets z)

theorem against_triples (z : Targets C) : ¬Double :=
  fun h => against_each z le_rfl ((fixed_iff le_rfl).mpr h)

theorem barriers (d : Double) (C : ℕ) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ j ≥ s, ∀ h : width C ≤ j,
      ¬Target (configure (s := s) h) := by
  have u : ¬Targets C := fun t => against_triples t d
  unfold Targets at u
  push Not at u
  exact u

#print axioms low_targets
#print axioms against_each
#print axioms against_triples
#print axioms barriers
end Bounds562.Trial
