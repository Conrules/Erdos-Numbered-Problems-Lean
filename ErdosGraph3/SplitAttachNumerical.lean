import ErdosGraph3.SplitAttachDirect

/-!
# Explicit error budgets for the repeated insertion

The precision is linear in the rarity price and the pair log cap
before the price of the pair-star estimate. The number of futures
appears in a logarithm in the sharp error calculation.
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

variable {k : ℕ} {d M : ℝ}

def width (k : ℕ) := ((2:ℝ)^k)^2

theorem width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

theorem marks_card (k : ℕ) : (Fintype.card (Marks k) : ℝ) ≤ width k := by
  have h := Fintype.card_le_of_injective (fun j : Marks k => j.val) Subtype.val_injective
  rw [Fintype.card_prod,idx_size] at h
  rw [width,sq]
  exact_mod_cast h

def sharpCost (m k : ℕ) (M d : ℝ) :=
  d + width k*M + log (8*m*(1+width k))

theorem fee_aux (m₀ : 0 < m) (k : ℕ) (M d : ℝ) :
    (m:ℝ) * exp (width k*M) * ((1+width k)*exp (-sharpCost m k M d)) = exp (-d)/8 := by
  have p := width_pos k
  unfold sharpCost
  rw [neg_add,neg_add,exp_add,exp_neg (log _),exp_log (by positivity),exp_add,
    exp_neg (width k*M)]
  field_simp

theorem fee_bound (m₀ : 0 < m) (l : 0 ≤ L)
    (r : sharpCost m k M d ≤ R) (h : R + overhead (2^k) L ≤ H) :
    m * exp (((2:ℝ)^k)^2*M)*(exp (-R) + Fintype.card (Marks k) * err k L H) ≤
      exp (-d)/8 := by
  have b : err k L H ≤ exp (-R) := by
    have a := envelope (k := 2^k) (Nat.le_succ _) l h
    push_cast at a
    exact a
  have g : 0 ≤ err k L H := by unfold err; positivity
  rw [← fee_aux m₀ k M d]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul,one_mul]
  have v : exp (-R) ≤ exp (-sharpCost m k M d) := exp_le_exp.mpr (neg_le_neg r)
  exact add_le_add v (mul_le_mul (marks_card k) (b.trans v) g (width_pos k).le)

theorem slack_bound (da : 0 ≤ a) (p : 0 ≤ δ) (pb : 0 < b) (ub : b ≤ 1)
    (h : 4*((2:ℝ)^k+1)*δ ≤ b)
    (u : 100*m*width k*b ≤ 1) (v : 100*m*width k*a ≤ 1) :
    m * (tol k b + Fintype.card (Marks k)*(scale k δ*(5*a))) ≤ 1/2 := by
  have r : scale k δ ≤ 2 := (exp_cut pb ub
    (show (2:ℝ)^k*δ ≤ b/4 by linarith only [h,p])).trans (by linarith)
  have s : 0 ≤ scale k δ := (exp_pos _).le
  have e := mul_le_mul (marks_card k)
    (mul_le_mul_of_nonneg_right r (show 0 ≤ 5*a by positivity))
    (by positivity) (width_pos k).le
  unfold tol
  change _ * (12 * width k * b + _) ≤ _
  linarith only [u,v,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α := ℝ) m)]

#print axioms fee_bound
#print axioms slack_bound
end Bounds562.Star.Attach
