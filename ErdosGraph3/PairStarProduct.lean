import ErdosGraph3.PairStarBalanced

/-!
# Dyadic lists of leaves with different sampling laws

The centre is averaged against μ. Each leaf has its own
law and its own pair weight. All estimates are expressed in
terms of the product on the original independent list.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {V X Y W : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype W]
  {μ : Law V} {σ : Law X} {τ : Law Y} {ρ : Law W}
  {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

variable {F : X → V → ℝ} {G : Y → V → ℝ} {f : X → ℝ} {g : Y → ℝ}

def star (m : ℕ) (K : idx m → X → V → ℝ) (x : Block X m) (v : V) :=
  ∏ j, K j (entry m x j) v

def allLarge (μ : Law V) (m : ℕ) (K : idx m → X → V → ℝ) (b : ℝ) (x : Block X m) :=
  ∀ j, 1-b ≤ z μ (K j) (entry m x j)

structure Leaves (μ : Law V) (m : ℕ) (S : Laws X m) (K : idx m → X → V → ℝ)
    (L H δ : ℝ) : Prop where
  cap : ∀ j x v, 0 ≤ K j x v ∧ K j x v ≤ exp L
  tests : ∀ j, Rectangle μ (entry m S j) (K j) (1+δ) (exp (-H))

variable {S : Laws X m} {K : idx m → X → V → ℝ}

omit [Fintype X] [Fintype V] in
lemma star_split (K : idx (m+1) → X → V → ℝ) :
    star (m+1) K =
      join (star m (fun j => K (Sum.inl j))) (star m (fun j => K (Sum.inr j))) := by
  funext x v
  change (∏ j : idx m ⊕ idx m, K j (entry (m+1) x j) v) = _
  rw [Fintype.prod_sum_type]
  rfl

omit [Fintype X] in
lemma all_split (μ : Law V) (K : idx (m+1) → X → V → ℝ) (b : ℝ) :
    allLarge μ (m+1) K b = both (allLarge μ m (fun j => K (Sum.inl j)) b)
      (allLarge μ m (fun j => K (Sum.inr j)) b) := by
  funext x
  apply propext
  constructor
  · intro h
    exact ⟨fun j => h (Sum.inl j),fun j => h (Sum.inr j)⟩
  intro h j
  change idx m ⊕ idx m at j
  cases j with
  | inl j => exact h.1 j
  | inr j => exact h.2 j

omit [Fintype X] [Fintype V] in
lemma star_zero (K : idx 0 → X → V → ℝ) : star 0 K = K () := by
  funext x v
  change (∏ j : Unit, K j x v) = _
  simp

omit [Fintype X] in
lemma all_zero (μ : Law V) (K : idx 0 → X → V → ℝ) (b : ℝ) :
    allLarge μ 0 K b = fun x => 1-b ≤ z μ (K ()) x := by
  funext x
  exact propext ⟨fun h => h (),fun h (j : Unit) => by cases j; exact h⟩

theorem Leaves.checked (w : Range n L δ b) (e : Odd p) (l : 2^m ≤ n)
    (u : Leaves μ m S K L H δ) :
    Checked μ (draw m S) (star m K) (allLarge μ m K b) (2^m) n p L H b δ := by
  induction m with
  | zero =>
    rw [star_zero,all_zero,pow_zero]
    exact seed (Kernel.one w.cap (u.tests ()) (u.cap ())) n p b
  | succ m ih =>
    rw [pow_succ,mul_two] at l
    have l₀ : 2^m ≤ n := by omega
    have q : Leaves μ m (Prod.fst S) (fun j => K (Sum.inl j)) L H δ :=
      ⟨fun j => u.cap (Sum.inl j),fun j => u.tests (Sum.inl j)⟩
    have r : Leaves μ m (Prod.snd S) (fun j => K (Sum.inr j)) L H δ :=
      ⟨fun j => u.cap (Sum.inr j),fun j => u.tests (Sum.inr j)⟩
    rw [star_split,all_split,pow_succ,mul_two]
    exact Checked.merge w e (one_le_pow₀ (by decide)) l (ih l₀ q) (ih l₀ r)

#print axioms star_split
#print axioms all_split
#print axioms Leaves.checked
end Bounds562.Star
