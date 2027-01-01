import ErdosGraph3.SplitScreenBlock

/-!
# Discarding exceptional tuples from a weighted witness

After paying for the cap of the full old product, at least
half the threshold mass survives. Zero-probability tuples are
also discarded, so every retained coordinate is on its screen.
-/

noncomputable section
namespace Bounds562.Star.Screen
open Finset Real Split
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ ρ ξ ζ : Law X} {ν τ : Law Y} {F G : X → Y → ℝ}
  {a b c r R L H M δ η ε e : ℝ}

variable {k : ℕ} {T : Laws X k} {B : X → X → Y → ℝ} {S : X → Prop}

variable {d D A t : ℝ} {C : Family X M} {W : Block X k → ℝ}

def trim (ξ : Law X) (P Q : X → Prop) (x : X) := P x ∧ 0 < ξ x ∧ ¬Q x

lemma discard (ξ : Law X) (P Q : X → Prop) {w : X → ℝ}
    (u : ∀ x, w x ≤ exp A) :
    avg ξ w P ≤ avg ξ w (trim ξ P Q) + exp A * pr ξ Q := by
  rw [pr,avg,avg,avg,Finset.mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases a : 0 < ξ x
  · by_cases b : Q x
    · rw [if_pos b,if_neg (show ¬trim ξ P Q x from fun h => h.2.2 b),zero_add,mul_one,mul_comm (exp A)]
      split
      · exact mul_le_mul_of_nonneg_left (u x) a.le
      exact mul_nonneg a.le (exp_pos _).le
    have t : trim ξ P Q x ↔ P x := ⟨fun h => h.1,fun h => ⟨h,a,b⟩⟩
    simp [t,b]
  have z := le_antisymm (le_of_not_gt a) (ξ.pos x)
  simp [z]

def price (k : ℕ) (L M d η : ℝ) :=
  d + ((2:ℝ)^k)^2*M + L + log (2*((2:ℝ)^k)^2) - log η

lemma fee (v : 0 < η) (u : price k L M d η ≤ H) :
    exp (((2:ℝ)^k)^2*M) * (((2:ℝ)^k)^2 * charge L H η) ≤ exp (-d)/2 := by
  let a := ((2:ℝ)^k)^2
  have p : 0 < a := by unfold a; positivity
  have l : exp (a*M + (-H) + L + log (2*a) - log η) ≤ exp (-d) := by
    rw [exp_le_exp]
    change d+a*M+L+log (2*a)-log η ≤ H at u
    linarith only [u]
  rw [exp_sub _ (log η),exp_log v,exp_add,exp_log (by positivity),exp_add,exp_add] at l
  change exp (a*M) * (a * (exp (-H) * exp L / η)) ≤ _
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right l (by norm_num))

theorem retained (ξ : Law X) (P Q : X → Prop) {w : X → ℝ}
    (u : ∀ x, w x ≤ exp A) (v : exp (-d) < avg ξ w P)
    (h : exp A * pr ξ Q ≤ exp (-d)/2) :
    exp (-d)/2 < avg ξ w (trim ξ P Q) := by
  linarith only [v,h,discard ξ P Q u]

#print axioms discard
#print axioms fee
#print axioms retained
end Bounds562.Star.Screen
