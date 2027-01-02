import ErdosGraph3.SplitMomentStar
import ErdosGraph3.SplitDeleteMarked

/-!
# Ordinary upper bounds from the one-sided local tests

Dropping all the triples at once gives a second estimate
that only needs the pair tests and the triple cap. This is
used on longer paths to preserve the middle error scale.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Bounds562.Star Bounds562.Star.Delete Split

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
  {S : I → Law X} {U T : Finset (Finset I)} {G W : Finset I → (I → X) → ℝ}
  {L D p η ε δ θ : ℝ}

def plain (S : I → Law X) (G W : Finset I → (I → X) → ℝ)
    (U T : Finset (Finset I)) :=
  Delete.integral S (fun x => layers W T x * layers G U x)

def fullBudget (n k : ℕ) (L D p η ε : ℝ) :=
  p^(n+k) + Delete.middle n k D p η + Delete.sharp n k L D p η ε

def plainBudget (n k : ℕ) (L D p ε : ℝ) :=
  exp (k*D) * Delete.budget p n 1 (exp (n*L)*ε)

theorem precise_plain (t : Triples S U T G W L D p η ε) :
    plain S G W U T ≤ fullBudget U.card T.card L D p η ε := by
  have a : Delete.Bound (fun _ : I → X => (1:ℝ)) 1 :=
    ⟨zero_le_one,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have j := t.upper (R := ∅) (V := ∅) a a (fun e _ => Seen.one e 1)
    (empty_subset _) (fun e _ _ => ⟨Seen.one e 1,Seen.one e 2⟩)
    (empty_subset _) (fun e _ _ => ⟨Seen.one e 1,by simp⟩)
  simpa [plain,fullBudget,Delete.count,density,mix,layers,Delete.integral,mean_const] using j

theorem coarse_plain (t : Pairs S U G L p ε) (s : Simple T 3 W D) :
    plain S G W U T ≤ plainBudget U.card T.card L D p ε := by
  have a : Delete.Bound (fun _ : I → X => (1:ℝ)) 1 :=
    ⟨zero_le_one,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  have j := t.middle Subset.rfl a (fun e _ => Seen.one e 1)
  have h : plain S G W U T ≤ exp (T.card*D) * density S (fun _ => 1) G U := by
    rw [plain,density,Delete.integral,Delete.integral,← Star.left]
    apply mean_mono
    intro x
    have q := (mix_bound a a s).2 x
    simp only [mix,one_mul] at q ⊢
    exact mul_le_mul_of_nonneg_right q.2 (t.simple.nonneg x)
  refine h.trans ?_
  rw [plainBudget]
  exact mul_le_mul_of_nonneg_left (by simpa only [Delete.integral,mean_const] using j)
    (exp_pos _).le

#print axioms precise_plain
#print axioms coarse_plain
end Bounds562.Cubic
