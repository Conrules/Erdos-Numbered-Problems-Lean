import ErdosGraph3.EarlyRamseyExponent

/-!
# A short-prefix criterion against Erdős 562 and 564

It is enough to cover arbitrarily long initial segments of
the refinement, at just one sufficiently large target per
length. All tested clique sizes can stay above the square
root of the initial target. The existence of these cuts remains
a separate question.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {s i j n q C N t : ℕ} {L R D H : ℝ} {P : Plan s L}

open Filter Asymptotics Rado

def Prefixes (C : ℕ) : Prop := ∀ S : ℕ, ∃ s ≥ S, ∃ j ≥ s, Prefix C s j

theorem of_splitting (v : Splitting C) : Prefixes C := by
  intro S
  refine ⟨S,le_rfl,S+2,by omega,prefix_of_splitting v (by omega) ?_⟩
  exact le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_right (by decide) (by omega))

lemma cube_below (v : 10 ≤ s) : s^3 ≤ 2^s := by
  induction s,v using Nat.le_induction with
  | base => decide
  | succ s v ih =>
    rw [pow_succ 2 s]
    have d : (s+1)^3 ≤ 2*s^3 := by
      obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le v
      ring_nf
      omega
    exact d.trans (by omega)

lemma small_ratio {c : ℝ} (a : 0 < c) (v : 10 ≤ s) (g : 4*coeff C < c*s) :
    coeff C * (s+3:ℝ)^2 < c * (2:ℝ)^s := by
  have u : (10:ℝ) ≤ s := by exact_mod_cast v
  have e : (s:ℝ)^3 ≤ 2^s := by exact_mod_cast cube_below v
  have x : (s+3:ℝ)^2 ≤ 4*(s:ℝ)^2 := by nlinarith only [u]
  linarith only [mul_le_mul_of_nonneg_left x (coeff_pos C).le,
    mul_lt_mul_of_pos_right g (show 0 < (s:ℝ)^2 by positivity),
    mul_le_mul_of_nonneg_left e a.le]

theorem low_targets (z : Prefixes C) (c : ℝ) (a : 0 < c) (N : ℕ) :
    ∃ k ≥ N, Rado.L 3 k < c*k := by
  obtain ⟨M,b⟩ := exists_nat_gt (4*coeff C/c)
  obtain ⟨s,e,j,v,u⟩ := z (N+10+width C+M)
  have q : 4*coeff C < c*s := by
    rw [mul_comm c,←div_lt_iff₀ a]
    exact b.trans_le (Nat.cast_le.mpr (by omega))
  have t := mul_lt_mul_of_pos_right (small_ratio a (by omega) q)
    (show 0 < (2:ℝ)^j by positivity)
  refine ⟨2^(j+s),le_trans (by omega : N ≤ j+s) (Nat.lt_two_pow_self.le),?_⟩
  apply (prefix_bound u v (by omega)).trans_lt
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_comm ((2:ℝ)^j),←mul_assoc]
  exact t

theorem against_each {r : ℕ} (z : Prefixes C) (h : 3 ≤ r) :
    ¬ ((fun k => log^[r-1] (Bounds562.R r k)) =Θ[atTop] (fun k : ℕ => (k:ℝ))) :=
  (exceptional h).mpr (low_targets z)

theorem against_triples (z : Prefixes C) : ¬Double :=
  fun h => against_each z le_rfl ((fixed_iff le_rfl).mpr h)

theorem obstruction (h : Double) (C : ℕ) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ j ≥ s, ¬Prefix C s j := by
  have a : ¬Prefixes C := fun z => against_triples z h
  unfold Prefixes at a
  push Not at a
  exact a

#print axioms of_splitting
#print axioms low_targets
#print axioms against_each
#print axioms against_triples
#print axioms obstruction
end Bounds562.Early
