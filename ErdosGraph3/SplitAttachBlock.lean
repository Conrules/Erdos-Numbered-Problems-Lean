import ErdosGraph3.SplitAttachIntegral

/-!
# Attachment for the dyadic laws of a split

The centre can itself be a tuple. Lower bounds on the individual
leaf means are needed only on the positive support of the prescribed
leaf laws. The dyadic product on the old tuple may be any bundle of
the weight family.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies

variable {X V J Y : Type} [Fintype X] [Fintype V] [Fintype J] [Fintype Y]
  {μ : Law V} {σ : Law X} {a b c d e M H R L η ε δ : ℝ} {n k : ℕ}
  {F : X → V → ℝ} {P : X → Prop} {B : J → X → V → Prop}

variable {T : Laws X k} {U : Block X k → Prop} {W : Block X k → ℝ}
  {K : idx k → X → V → ℝ} {D : J → Block X k → V → Prop} {C : Family X M}

def full (k : ℕ) (K : idx k → X → V → ℝ) (x : Block X k) := kernel K (entry k x)

def ready (μ : Law V) (k : ℕ) (K : idx k → X → V → ℝ) (b : ℝ) (T : Laws X k) :=
  ∀ i x, 0 < entry k T i x → 1-b ≤ z μ (K i) x

def tol (k : ℕ) (b : ℝ) := 12*((2:ℝ)^k)^2*b

theorem block_lower (t : Suite μ (entry k T) K (2^k) L b H)
    (p : 0 < b) (v : b ≤ 1) (w : price (tune (2^k)) (2^k) L b R ≤ H)
    (g : ready μ k K b T) (U : Block X k → Prop) :
    pr (draw k T) (fun x => U x ∧ z μ (full k K) x < 1-tol k b) ≤ exp (-R) := by
  have j := t.quadratic_bound p v (by positivity) w
  rw [← Screen.project_block] at j
  push_cast at j
  refine le_trans ?_ j
  unfold pr avg
  apply sum_le_sum
  intro x _
  by_cases a : 0 < draw k T x
  · by_cases r : U x ∧ z μ (full k K) x < 1-tol k b
    · have l : large μ K b (entry k x) :=
        fun i => g i _ (Screen.point_pos T x a i)
      have y : exception μ (kernel K) (large μ K b) b (tol k b) (entry k x) := by
        refine Or.inr ⟨l,lt_of_lt_of_le ?_ (neg_le_abs _)⟩
        have l' : z μ (kernel K) (entry k x) < 1-tol k b := r.2
        linarith only [l']
      unfold tol at *
      rw [if_pos r,if_pos y]
    · rw [if_neg r]
      split <;> first | exact le_rfl | positivity
  · have n := le_antisymm (le_of_not_gt a) ((draw k T).pos x)
    simp [n]

theorem bundle (t : Suite μ (entry k T) K (2^k) L b H)
    (p : 0 < b) (v : b ≤ 1) (w : price (tune (2^k)) (2^k) L b R ≤ H)
    (g : ready μ k K b T) (m : 0 ≤ M) (z : Bundle C d k T W)
    (big : exp (-d)/2 < avg (draw k T) W U)
    (marks : Against (draw k T) U (total μ (full k K) D) c e)
    (slack : tol k b + c ≤ 1/2)
    (fee : exp (((2:ℝ)^k)^2*M)*(exp (-R)+e) ≤ exp (-d)/8) :
    exp (-d)/8 < joint (draw k T) μ W U (full k K) D :=
  eighth (fun x _ => prod_nonneg (fun i _ => (t.cap i (entry k x i) _).1))
    (by unfold tol; positivity) (block_lower t p v w g U) marks (exp_pos _).le
    (z.bounds m) big slack fee

#print axioms block_lower
#print axioms bundle
end Bounds562.Star.Attach
