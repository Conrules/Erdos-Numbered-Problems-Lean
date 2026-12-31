import ErdosGraph3.SkewEntropyPrice

/-!
# Real tolerances in a finite list of groups

Round each tolerance at a binomial mode. The exponential
cost is additive and the order is unchanged by rounding.
-/

noncomputable section
namespace Bounds563.Profile
open Finset SimpleGraph Filter Real Bounds563 Bounds563.Select Bounds563.Plan Bounds563.Entropy
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

variable {L R : List ℝ}

def proper (L : List ℝ) := ∀ p ∈ L, 0 < p ∧ p ≤ 1/2

def schedule (t : ℕ) (L : List ℝ) := L.map (mode t)

def cost : List ℝ → ℝ
  | [] => 0
  | p::L => rate p + cost L

def extra : List ℝ → ℝ
  | [] => 0
  | p::L => (log 4-log p) + extra L

def bias : List ℝ → ℝ
  | [] => 0
  | p::L => 2*p*L.length + bias L

lemma proper_cons : proper (p::L) ↔ (0 < p ∧ p ≤ 1/2) ∧ proper L := by
  simp [proper]

lemma cost_nn (L : List ℝ) : 0 ≤ cost L := by
  induction L with
  | nil => exact le_rfl
  | cons p L h => exact add_nonneg (rate_nn p) h

lemma fits (t : ℕ) (a : proper L) : valid t (schedule t L) := by
  intro w i
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp i
  obtain ⟨j,f⟩ := a _ h
  exact mode_le _ j (by linarith)

lemma order_eq (t : ℕ) (L : List ℝ) :
    order t (schedule t L) = L.length*t := by simp [order,schedule]

lemma log_need (t : ℕ) (a : proper L) :
    log (need t (schedule t L)) ≤ (t:ℝ) * cost L + L.length*log (t+1:ℝ) + extra L := by
  induction L with
  | nil => simp [schedule,need,cost,extra]
  | cons p L ih =>
    obtain ⟨⟨h,q⟩,b⟩ := proper_cons.mp a
    have v := price_pos (mode_le t h (by linarith))
    have w := zero_lt_one.trans_le (need_one (fits t b))
    rw [show schedule t (p::L) = mode t p :: schedule t L from rfl,need,log_mul v.ne' w.ne',
      cost,extra,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith only [ih b,log_price t h q]
#print axioms fits
#print axioms order_eq
#print axioms log_need
end Bounds563.Profile
