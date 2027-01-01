import ErdosGraph3.SplitRamseyPair

/-!
# A probability bound for active pairs and child classes

Only a cover by at most n children is needed. Overlap is
harmless. The active part must be small for every admissible
law, since the last law has not yet been chosen.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {V : Type} [Fintype V] {σ μ ν : Law V}
  {a b d h r R L : ℝ} {p i n q t : ℕ}

theorem unionCost (σ : Law V) (P A : V → Prop) (G : Fin n → V → Prop)
    (h : ∀ x, P x → A x ∨ ∃ j, G j x)
    (z : pr σ A ≤ a) (u : ∀ j, pr σ (G j) ≤ b) : pr σ P ≤ a+n*b := by
  have ub : ∑ j, pr σ (G j) ≤ n*b := by
    refine (sum_le_sum (s := univ) (fun j _ => u j)).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  refine le_trans ?_ (add_le_add z ub)
  unfold pr avg
  rw [sum_comm (s := (univ : Finset (Fin n))),←sum_add_distrib]
  apply sum_le_sum
  intro x _
  have l : 0 ≤ σ x * 1 := by simpa using σ.pos x
  have m : ∀ j, 0 ≤ (if G j x then σ x * 1 else 0) := fun j => by split <;> first | exact l | exact le_rfl
  have w := sum_nonneg (s := univ) (fun j _ => m j)
  have k : 0 ≤ (if A x then σ x * 1 else 0) := by split <;> first | exact l | exact le_rfl
  split
  · rename_i i
    rcases h x i with e|⟨j,e⟩
    · rw [if_pos e]
      exact le_add_of_nonneg_right w
    have d := single_le_sum (s := univ) (fun j _ => m j) (mem_univ j)
    rw [if_pos e] at d
    exact le_add_of_nonneg_of_le k d
  exact add_nonneg k w

variable {F : Family V L} {c : Finset V → Bool} {E G A : SimpleGraph V}
  {D B δ : ℝ}

def Cover (E A : SimpleGraph V) (H : Fin n → SimpleGraph V) : Prop :=
  ∀ x y, E.Adj x y → A.Adj x y ∨ ∃ j, (H j).Adj x y

structure Cut (F : Family V L) (c : Finset V → Bool) (σ μ : Law V)
    (B r b h d δ : ℝ) (i : ℕ) (E A : SimpleGraph V) (H : Fin n → SimpleGraph V) : Prop where
  cover : Cover E A H
  active : ∀ ν, Dom r ν μ → pairs ν A ≤ δ
  child : ∀ j, Rare F c μ r d i (H j) ∨ Extend F c σ μ B r b h i E (H j)

variable {H : Fin n → SimpleGraph V}

lemma Cut.total (x : Cut F c σ μ B r b h d δ i E A H)
    (w : Dom r ν μ) (u : ∀ j, pairs ν (H j) ≤ a) : pairs ν E ≤ δ+n*a :=
  unionCost (ν.prod ν) (fun y => E.Adj y.1 y.2) (fun y => A.Adj y.1 y.2)
    (fun j y => (H j).Adj y.1 y.2) (fun y => x.cover y.1 y.2) (x.active ν w) u

lemma Cut.small (x : Cut F c σ μ B r b h d δ i E A H)
    (s : Rare F c σ R D (i+1) E) (m : Dom B μ σ)
    (l : 0 ≤ L) (y : 0 ≤ r) (j : r+B ≤ R)
    (z : 0 ≤ d) (w : 0 ≤ b) (u : d+b+log 2 ≤ D)
    (o : d+((2:ℝ)^i)^2*L+log 2 ≤ h) (k : Fin n) :
    Rare F c μ r d i (H k) :=
  (x.child k).elim id fun v => descend s v m l y j z w u o

#print axioms unionCost
#print axioms Cut.total
#print axioms Cut.small
end Bounds562.Split
