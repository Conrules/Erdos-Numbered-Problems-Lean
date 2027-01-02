import ErdosGraph3.SplitAttachQuarter
import ErdosGraph3.SplitAttachRed

/-!
# A common red extension set from a failed rarity test

Under a single fine rectangle estimate on the receiver and a mask
detecting blue triples or collisions, there is a red clique with
many admissible future vertices. No centre or comparison on longer
lists is required as input.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies Trial

variable {X V J : Type} [Fintype X] [Fintype V] [Fintype J]
  {A : Request X} {σ : Law X} {E : SimpleGraph X} {t : Receiver A σ E}
  {T : Laws X A.k} {U : Block X A.k → Prop} {W : Block X A.k → ℝ}
  {a : ℝ}

variable {b L δ H R : ℝ} {D : X → X → X → Prop}

variable {m : ℕ}

open Bounds86

variable {k : ℕ} {S : Finset X} {y : X} {c : Finset X → Bool}

theorem common (y : Budget t δ H b R) (r : Precise t δ H)
    (w : ∀ x z v, ind (D x z v) ≤ t.B x z v)
    (m₀ : 0 ≤ A.M) (h : Insertion t) :
    ∃ x : Block X A.k, insist t x ∧
      exp (-((2:ℝ)^A.k*t.L))/4 < pr t.τ (safe (flag A.k D) x) := by
  obtain ⟨T,p,s,W,z,U,q,g⟩ := h
  let Z := y.centre (T := T) (fun i => change r (p i)) w
  have f := block_lower Z.suite Z.pos Z.small Z.sharp Z.leaf U
  have v := Z.marks.mark Z.cn (U := U) (fun x hx => (g x hx).2)
  have e := Z.pos
  have u : ∀ x i, 0 ≤ full A.k Z.K x i :=
    fun x i => prod_nonneg (fun j _ => (Z.suite.cap j (entry _ x j) i).1)
  obtain ⟨x,hx,j⟩ := witness u (by unfold tol; positivity) f v (exp_pos _).le
    (z.bounds m₀) q Z.slack Z.fee
  refine ⟨x,g x hx,substantial j ?_⟩
  intro a
  have l := (kernel_values (idx_size A.k).le Z.suite.logcap Z.suite.cap (entry _ x) a).2
  push_cast at l
  exact l

theorem red {ζ : Law X} (k₀ : 1 ≤ A.k) (l : 1 ≤ t.L) (a : t.a ≤ allowance 1 A.k)
    (r : Precise t (precision 1 A.k) (depth 1 A.k A.M A.d t.L))
    (w : ∀ x z v, ind (obstruction A.colour x z v) ≤ t.B x z v)
    (m₀ : 0 ≤ A.M) (v : Dom 1 ζ σ)
    (p : Screen.passes ζ t.screen) (h : ¬ Rare A.family A.colour ζ A.r A.d A.k E) :
    ∃ S : Finset X, S.card = 2^A.k ∧ (∀ u ∈ S, ∀ z ∈ S, u ≠ z → E.Adj u z) ∧
      MonoOn 3 A.colour S true ∧
        exp (-((2:ℝ)^A.k*t.L))/4 < pr t.τ (admits A.colour S) := by
  obtain ⟨x,⟨j,_⟩,e⟩ := common (schedule (by decide : 0 < 1) l a).toBudget r w m₀
    (t.insert m₀ v p h)
  exact ⟨_,j.1,j.2.1,j.2.2,e.trans_le (avg_mono _ (fun _ => zero_le_one)
    (fun _ g => admission k₀ j g))⟩

#print axioms common
#print axioms red
end Bounds562.Star.Attach
