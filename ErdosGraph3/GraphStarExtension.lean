import ErdosGraph3.GraphStarConcentrate

/-!
# Extension densities for arbitrary finite rooted graphs

For n positions it suffices to take 16nδ ≤ b and 32n³b ≤ ε.
The required log precision is explicit. Only a one-sided leaf
degree bound into each centre is used. The probability is for
independent roots, with no root-only graph factors included.
This verifies the graph consequence of the pair-star estimate
in Section 2.1 of Hexagon 2612.02598v2, a local step only.
-/

noncomputable section
namespace Bounds562.Star.Graph
open Finset Real Split
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
  {S : I → Law X} {T : I → I → X → X → ℝ}
  {E : Finset I} {i : I}
  {L H R δ ε b a c d e A B : ℝ} {n : ℕ}

variable {M : (I → X) → ℝ}

variable {r : I → ℕ}

structure Model (S : I → Law X) (T : I → I → X → X → ℝ) (E : Finset I)
    (n : ℕ) (L H R δ b ε : ℝ) : Prop where
  size : Fintype.card I = n
  positive : 0 < n
  bpos : 0 < b
  small : b ≤ 1
  precision : 0 ≤ δ
  narrow : δ ≤ L
  scale : 16*n*δ ≤ b
  target : ε ≤ 1
  loss : 32*(n:ℝ)^3*b ≤ ε
  price : budget (paddedSize n) L b (depth n L ε R) ≤ H
  cap : ∀ i ∈ E, ∀ j x w, 0 ≤ T i j x w ∧ T i j x w ≤ exp L
  pair : ∀ i ∈ E, ∀ j, Rectangle (S i) (S j) (T i j) (1+δ) (exp (-H))
  enough : ∀ i ∈ E, ∀ j x, 1-b ≤ z (S i) (T i j) x

omit [DecidableEq I] in
lemma Model.pos (m : Model S T E n L H R δ b ε) : 0 < ε := by
  have h := m.positive
  have p := m.bpos
  exact lt_of_lt_of_le (by positivity) m.loss

omit [DecidableEq I] in
lemma Model.loss_bound (m : Model S T E n L H R δ b ε) :
    4*n*(8*(n:ℝ)^2*b) ≤ ε := by linarith only [m.loss]

theorem Model.local_estimate (m : Model S T E n L H R δ b ε) :
    Local S T E L (8*(n:ℝ)^2*b) (depth n L ε R) := by
  refine ⟨m.cap,?_⟩
  intro i h
  have j := pair_stars (S i) S (T i) m.size m.positive m.bpos m.small m.precision
    m.narrow m.scale (m.cap i h) (m.pair i h) m.price
  refine le_trans (avg_mono _ (fun _ => zero_le_one) ?_) j
  exact fun x k => .inr ⟨fun t => m.enough i h t (x t),k⟩

theorem Model.relative (m : Model S T E n L H R δ b ε) (w : Ordered T E r)
    (d : Roots E M) (h : ∀ x, 0 ≤ M x ∧ M x ≤ 1) :
    |mean (productLaw S) (fun x => M x * density S T E x) - mean (productLaw S) M| ≤
      ε/2 * mean (productLaw S) M + ε/4 * exp (-R) := by
  have p := m.bpos
  exact root_test (m.precision.trans m.narrow) m.positive m.size m.pos m.target
    (by positivity) m.loss_bound w m.local_estimate d h

theorem Model.extension (m : Model S T E n L H R δ b ε) (w : Ordered T E r) :
    pr (productLaw S) (fun x => ε < |density S T E x - 1|) ≤ exp (-R) := by
  apply Inspected.tails m.pos
  intro P
  refine m.relative w ?_ (fun _ => ⟨ind_pos _,ind_le _⟩)
  intro x y l
  exact congrArg (fun z => ind (P z)) (density_roots S T E x y l)

theorem Model.count (m : Model S T E n L H R δ b ε) (w : Ordered T E r) (p : 0 ≤ R) :
    |mean (productLaw S) (weight T E) - 1| ≤ ε := by
  have h : Roots E (fun _ : I → X => (1:ℝ)) := fun _ _ _ => rfl
  have y := m.relative w h (fun _ => ⟨zero_le_one,le_rfl⟩)
  rw [←tested S T h,integral,mean_const] at y
  simp only [one_mul,mul_one] at y
  have z : exp (-R) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr p)
  linarith only [y,m.pos,mul_le_mul_of_nonneg_left z m.pos.le]

#print axioms Model.local_estimate
#print axioms Model.extension
#print axioms Model.count
end Bounds562.Star.Graph
