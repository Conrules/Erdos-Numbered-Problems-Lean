import ErdosGraph3.ShadowEnergySupport

/-!
# The total crossing count at a root

A represented vertex is exceptional only against its own
block. Charging up to 2h there handles every repetition.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

lemma System.pair_cap (b : System G B h κ) (a : G.Adj i x) (d : G.Adj i z) :
    joined G B i x z + joined G B i z x ≤
      (κ:ℝ) + if z ∈ insert x (B i x) then 2*(h:ℝ) else 0 := by
  by_cases p : z ∈ insert x (B i x)
  · rw [if_pos p]
    linarith only [b.joined_le i x z,b.joined_le i z x,Nat.cast_nonneg κ (α := ℝ)]
  rw [if_neg p,add_zero]
  simp only [mem_insert,not_or] at p
  exact b.cross a d p.1 p.2

lemma System.row_cap (b : System G B h κ) (p : 1 ≤ h)
    (u : ∀ z ∈ S, G.Adj i z) (a : G.Adj i x) :
    ∑ z ∈ S, (joined G B i x z + joined G B i z x) ≤ mass S * κ + 4*(h:ℝ)^2 := by
  have t := sum_le_sum (s := S) fun z d => b.pair_cap a (u z d)
  rw [sum_add_distrib (f := fun _ => (κ:ℝ)),← sum_filter,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at t
  let F := S.filter fun z => z ∈ insert x (B i x)
  have q : mass F ≤ mass (B i x) + 1 := by
    have r : F ⊆ insert x (B i x) := fun z m => (mem_filter.mp m).2
    exact_mod_cast (card_le_card r).trans (card_insert_le _ _)
  have w : (1:ℝ) ≤ h := by exact_mod_cast p
  have v : mass F ≤ 2*h := by linarith only [q,b.bound i x,w]
  exact t.trans (add_le_add le_rfl (show mass F*(2*h) ≤ 4*(h:ℝ)^2 by
    linarith only [mul_le_mul_of_nonneg_right v (show (0:ℝ) ≤ 2*h by positivity)]))

lemma System.cross_cap (b : System G B h κ) (p : 1 ≤ h)
    (u : ∀ z ∈ S, G.Adj i z) :
    ∑ x ∈ S, ∑ z ∈ S, joined G B i x z ≤ κ*(mass S)^2/2 + 2*(h:ℝ)^2*mass S := by
  have t := sum_le_sum (s := S) fun x a => b.row_cap p u (u x a)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at t
  rw [sum_comm (f := fun x z => joined G B i z x)] at t
  unfold mass
  linarith only [t]

#print axioms System.pair_cap
#print axioms System.row_cap
#print axioms System.cross_cap
end Bounds1178.Energy
