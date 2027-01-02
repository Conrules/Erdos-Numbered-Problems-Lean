import ErdosGraph3.SplitAttachBlock

/-!
# From individual upper tests to the insertion integral

For every marked obstruction compare its cost against the original
two-row response. These are the one-sided masked tests of the form
(2.16) in Alweiss, Hexagon 2612.02598v2. On the set from the receiver,
all reference responses are small.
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

def Compare (σ : Law X) (f g : X → ℝ) (c b e : ℝ) :=
  ∀ Q : X → Prop, avg σ f Q ≤ c * avg σ g Q + b * pr σ Q + e

theorem upper {g : X → ℝ} (r : ∀ x, P x → g x ≤ a) : avg σ g P ≤ a * pr σ P := by
  rw [pr,avg,avg,mul_sum]
  refine sum_le_sum ?_
  intro x _
  by_cases h : P x
  · rw [if_pos h,if_pos h,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_right (r x h) (σ.pos x)
  simp [h]

theorem Compare.mark {f g : X → ℝ} (t : Compare σ f g c b e)
    (pc : 0 ≤ c) (r : ∀ x, P x → g x ≤ a) : Against σ P f (c*a + b) e := by
  intro Q h
  have m : avg σ g Q ≤ a * pr σ Q := upper (fun x k => r x (h x k))
  exact (t Q).trans (by linarith only [mul_le_mul_of_nonneg_left m pc])

variable {τ : Law X} {G : X → X → ℝ} {A : X → X → X → ℝ} {u : ℝ}

def ref (τ : Law X) (G : X → X → ℝ) (A : X → X → X → ℝ) (k : ℕ)
    (i j : idx k) (x : Block X k) := Screen.response τ G A (entry k x i) (entry k x j)

def Marked (μ : Law V) (T : Laws X k) (K : idx k → X → V → ℝ)
    (D : J → Block X k → V → Prop)
    (τ : Law X) (G : X → X → ℝ) (A : X → X → X → ℝ) (c u e : ℝ) :=
  ∀ j, ∃ i l : idx k, i ≠ l ∧
    Compare (draw k T) (loss μ (full k K) D j) (ref τ G A k i l) c u e

theorem Marked.mark (t : Marked μ T K D τ G A c u e) (pc : 0 ≤ c)
    (r : ∀ x, U x → Screen.low τ G A a k x) :
    Against (draw k T) U (total μ (full k K) D) (Fintype.card J*(c*a+u))
      (Fintype.card J*e) := by
  apply combine
  intro j
  obtain ⟨i,l,ne,v⟩ := t j
  exact v.mark pc (fun x h => r x h i l ne)

theorem marked_bundle (t : Suite μ (entry k T) K (2^k) L b H)
    (p : 0 < b) (v : b ≤ 1) (w : price (tune (2^k)) (2^k) L b R ≤ H)
    (g : ready μ k K b T) (m : 0 ≤ M) (z : Bundle C d k T W)
    (big : exp (-d)/2 < avg (draw k T) W U)
    (marks : Marked μ T K D τ G A c u e) (pc : 0 ≤ c)
    (r : ∀ x, U x → Screen.low τ G A a k x)
    (slack : tol k b + Fintype.card J*(c*a+u) ≤ 1/2)
    (fee : exp (((2:ℝ)^k)^2*M)*(exp (-R)+Fintype.card J*e) ≤ exp (-d)/8) :
    exp (-d)/8 < joint (draw k T) μ W U (full k K) D :=
  bundle t p v w g m z big (marks.mark pc r) slack fee

#print axioms Compare.mark
#print axioms Marked.mark
#print axioms marked_bundle
end Bounds562.Star.Attach
