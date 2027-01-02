import ErdosGraph3.SplitRoleClip
import ErdosGraph3.SplitRoleTagTests

/-!
# A single exceptional set for all replicated scores

This is the probabilistic part of the replication estimate. Each
comparison may have its own failure set. Only a clipped mean of the
full score is needed. The number of tests paid for is at most the
cube of one plus the total number of tags.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {X : Type*} [Fintype X] {μ : X → ℝ} {A B : X → Prop}

variable {I : Type*} {T : I → Type*} [∀ i, Fintype (T i)]

variable [Fintype I] {τ : ℝ} {s : Finset I}

variable {J : Type*} {S : Finset J} {a : J → Scope T} {v : X → J → ℝ}
  {G : X → Prop} {f : X → ℝ} {σ δ K H D L Z : ℝ}

def failure (G : X → Prop) (S : Finset J) (a : J → Scope T) (v : X → J → ℝ)
    (L : ℝ) (u : Finset I) (q : ∀ i, T i) (x : X) :=
  G x ∧ score S a (v x) q u < L

def simultaneous (G : X → Prop) (S : Finset J) (a : J → Scope T) (v : X → J → ℝ)
    (L D Z : ℝ) (x : X) :=
  G x ∧ (∀ j ∈ S, -Z ≤ v x j) ∧ (∑ j ∈ S, v x j ≤ L + D) ∧
    (∀ r, |score S a (v x) r univ - L| ≤ price T univ * (D + S.card * Z)) ∧
    ∀ j ∈ S, (a j).multiple.Nonempty → v x j + Z ≤ D + S.card * Z

theorem success (pn : ∀ x, 0 ≤ μ x) (r : ∀ i, T i)
    (kd : 0 ≤ K) (dp : 0 < D) (zt : 0 ≤ Z) (tn : 0 ≤ τ)
    (except : event μ (fun x => ¬G x) ≤ δ)
    (count : δ + testsCost T 3 * τ ≤ σ)
    (floor : ∀ x, G x → ∀ j ∈ S, -Z ≤ v x j)
    (agree : ∀ x, G x → f x = ∑ j ∈ S, v x j)
    (low : ∀ x, -K ≤ f x - L) (mean : ∑ x, μ x * (f x - L) ≤ H)
    (checks : ∀ u : Finset I, u.card ≤ 3 → ∀ q, event μ (failure G S a v L u q) ≤ τ) :
    event μ (fun x => ¬ simultaneous G S a v L D Z x) ≤ σ + (H + K * σ)/D := by
  let Bad (x : X) := ∃ u : Finset I, u.card ≤ 3 ∧ ∃ q, failure G S a v L u q x
  have small : event μ Bad ≤ testsCost T 3 * τ := by
    apply total_tests pn r _ tn _ checks
    intro u x p q h g
    have eqn : score S a (v x) q u = score S a (v x) p u :=
      sum_congr rfl (fun j _ => (a j).same (v x j) h)
    exact ⟨g.1,eqn.trans_lt g.2⟩
  let B (x : X) := ¬G x ∨ Bad x
  have loss : event μ B ≤ σ := (event_or pn (fun x => ¬G x) Bad).trans
    ((add_le_add except small).trans count)
  have g (x : X) (h : ¬B x) := not_not.mp (not_or.mp h).1
  have test (x : X) (h : ¬B x) (u : Finset I) (hu : u.card ≤ 3) (q : ∀ i, T i) :
      L ≤ score S a (v x) q u :=
    le_of_not_gt fun k => h (Or.inr ⟨u,hu,q,g x h,k⟩)
  have good (x : X) (h : ¬B x) : L ≤ f x := by
    rw [agree x (g x h),← score_empty S a (v x) r]
    exact test x h _ (by simp) r
  apply clip pn kd dp low good mean loss
  intro x hx b
  have w := g x hx
  rw [agree x w] at b
  have rep (q : ∀ i, T i) := replicate q (test x hx) zt (floor x w) b
  simp only [show L + D + S.card * Z - L = D + S.card * Z by ring] at rep
  exact ⟨w,floor x w,b,fun q => (rep q).1,(rep r).2⟩

#print axioms success
end Bounds562.Role
