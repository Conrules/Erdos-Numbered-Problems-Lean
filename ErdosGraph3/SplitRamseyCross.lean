import ErdosGraph3.SplitRamseyBlock

/-!
# Pair weights across two independent blocks

The law at either end of a pair determines which weights
are available. Every pair between the two blocks occurs once.
A missing factor can be filled with the constant one.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

structure Family (V : Type) [Fintype V] (L : ℝ) where
  allowed : ℝ → Law V → Law V → (V → V → ℝ) → Prop
  one : ∀ {d}, 1 ≤ d → ∀ σ ρ, allowed d σ ρ (fun _ _ => 1)
  up : ∀ {d b σ ρ k}, d ≤ b → allowed d σ ρ k → allowed b σ ρ k
  bound : ∀ {d σ ρ k}, allowed d σ ρ k → ∀ x y, 0 ≤ k x y ∧ k x y ≤ exp L

variable {V : Type} [Fintype V] {σ μ ν : Law V}
  {a b d h r R L : ℝ} {p i n q t : ℕ}

variable {X Y : Laws V i} {F : Family V L}
  {w u : Block V i → ℝ} {K : Block V (i+1) → ℝ}

def Across (F : Family V L) (d : ℝ) (i : ℕ) (X Y : Laws V i)
    (K : Block V (i+1) → ℝ) : Prop :=
  ∃ k : idx i → idx i → V → V → ℝ,
    (∀ j l, F.allowed d (entry i X j) (entry i Y l) (k j l)) ∧
    ∀ x y, K (x,y) = ∏ j, ∏ l, k j l (entry i x j) (entry i y l)

lemma Across.one (F : Family V L) (h : 1 ≤ d) (X Y : Laws V i) :
    Across F d i X Y (fun _ => 1) := by
  refine ⟨fun _ _ _ _ => 1,fun _ _ => F.one h _ _,?_⟩
  simp

lemma Across.mono (v : Across F d i X Y K) (h : d ≤ b) : Across F b i X Y K := by
  obtain ⟨k,l,g⟩ := v
  exact ⟨k,fun j m => F.up h (l j m),g⟩

lemma Across.bounds (v : Across F d i X Y K) (x y : Block V i) :
    0 ≤ K (x,y) ∧ K (x,y) ≤ exp (((2:ℝ)^i)^2*L) := by
  obtain ⟨k,l,g⟩ := v
  rw [g x y]
  have a := fun j m => F.bound (l j m) (entry i x j) (entry i y m)
  constructor
  · exact prod_nonneg (fun j _ => prod_nonneg fun m _ => (a j m).1)
  refine le_trans (b := ∏ _j : idx i, ∏ _m : idx i, exp L) ?_ ?_
  · apply prod_le_prod (fun j _ => prod_nonneg fun m _ => (a j m).1)
    exact fun j _ => prod_le_prod (fun m _ => (a j m).1) (fun m _ => (a j m).2)
  rw [prod_const,prod_const,card_univ,idx_size,←pow_mul,←Real.exp_nat_mul]
  push_cast
  exact le_of_eq (by rw [sq])

#print axioms Across.bounds
end Bounds562.Split
