import ErdosGraph3.SplitCreditChange

/-!
# An explicit bound on each local history

Charge one unit of floor(potential/σ) for every action.
An initial site of nonpositive energy has at most limit P
such units. This gives a direct bound without using an
independent assertion about the number of crossings.
-/

noncomputable section
namespace Bounds562.Game.Site

variable {P : Cost} {x y z : State P} {A D : ℝ} {n : ℕ}

def startValue (P : Cost) := 1 + P.t * reserve P + P.t * value P

def limit (P : Cost) := ⌊startValue P / P.σ⌋₊

theorem Change.lt (h : Change y x) : remaining y < remaining x := by
  unfold remaining
  apply Nat.lt_of_succ_le
  apply Nat.le_floor
  rw [Nat.cast_succ,le_div_iff₀ P.pos]
  have a := (le_div_iff₀ P.pos).mp (Nat.floor_le (div_nonneg (nonneg y) P.pos.le))
  linarith only [h.decrease,a]

theorem initial (e : x.energy ≤ 0) (p : x.pending = false) : remaining x ≤ limit P := by
  apply Nat.floor_mono
  apply div_le_div_of_nonneg_right _ P.pos.le
  have j := mul_nonneg (Nat.cast_nonneg (α := ℝ) x.stock) (reserve_pos P).le
  have k := mul_nonneg (Nat.cast_nonneg (α := ℝ) x.roles) (value_pos P).le
  simp only [potential,startValue,hold,p,Bool.false_eq_true,↓reduceIte]
  linarith only [j,k,e]

theorem local_bound (f : ℕ → State P) (e : (f 0).energy ≤ 0)
    (p : (f 0).pending = false)
    (h : ∀ i < n, Change (f (i+1)) (f i)) :
    n + remaining (f n) ≤ limit P := by
  induction n with
  | zero => simpa using initial e p
  | succ n ih =>
    have j := ih (fun i u => h i (Nat.lt_succ_of_lt u))
    have a := (h n (Nat.lt_succ_self n)).lt
    omega

theorem expand (P : Cost) :
    startValue P = 1 + P.t*(P.t+1:ℝ)*(P.ins+P.σ) + P.t*(P.promo+2*P.σ) := by
  unfold startValue value reserve
  ring

#print axioms Change.lt
#print axioms local_bound
#print axioms expand
end Bounds562.Game.Site
