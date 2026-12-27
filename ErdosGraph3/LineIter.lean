import ErdosGraph3.LineMoment

/-!
# Powers of a reversible averaging operator

The stationary law may vanish at isolated vertices. We work with
the finite averages directly and use no division by point masses.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

def go : ℕ → (V → ℝ) → V → ℝ
  | 0, f => f
  | n+1, f => C.act (go n f)

theorem go_zero (f : V → ℝ) : C.go 0 f = f := rfl

theorem go_next (n : ℕ) (f : V → ℝ) :
    C.go (n+1) f = C.act (C.go n f) := by rw [go]

theorem go_add (m n : ℕ) (f : V → ℝ) :
    C.go (m+n) f = C.go m (C.go n f) := by
  induction m with
  | zero => rw [zero_add,C.go_zero]
  | succ m ih => rw [Nat.succ_add,C.go_next,C.go_next m,ih]

theorem go_act (n : ℕ) (f : V → ℝ) :
    C.go n (C.act f) = C.act (C.go n f) := by
  have h : C.go 1 f = C.act f := by rw [C.go_next,C.go_zero]
  rw [← h,← C.go_add,C.go_next]

theorem go_plus (n : ℕ) (f g : V → ℝ) (x : V) :
    C.go n (fun y => f y+g y) x = C.go n f x + C.go n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [go_next,act]
    rw [(C.step x).congr ih,Law.add]

theorem go_minus (n : ℕ) (f g : V → ℝ) (x : V) :
    C.go n (fun y => f y-g y) x = C.go n f x - C.go n g x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [go_next,act]
    rw [(C.step x).congr ih,Law.sub]

theorem go_scale (n : ℕ) (r : ℝ) (f : V → ℝ) (x : V) :
    C.go n (fun y => r*f y) x = r*C.go n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [go_next,act]
    rw [(C.step x).congr ih,Law.left]

theorem go_const (n : ℕ) (r : ℝ) (x : V) :
    C.go n (fun _ => r) x = r := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [go_next,act,(C.step x).congr ih,Law.const]

theorem go_le {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (n : ℕ) (x : V) :
    C.go n f x ≤ C.go n g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [go_next,go_next]
    exact (C.step x).mono ih

theorem go_mean (n : ℕ) (f : V → ℝ) : C.a.E (C.go n f) = C.a.E f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change C.a.E (fun x => (C.step x).E (C.go n f)) = _
    rw [C.stationary,ih]

theorem go_sq (n : ℕ) (f : V → ℝ) (x : V) :
    C.go n f x ^ 2 ≤ C.go n (fun y => f y ^ 2) x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [go_next,go_next]
    exact ((C.step x).sq _).trans ((C.step x).mono ih)

theorem contract (n : ℕ) (f : V → ℝ) :
    C.a.E (fun x => C.go n f x ^ 2) ≤ C.a.E (fun x => f x ^ 2) :=
  (C.a.mono (C.go_sq n f)).trans_eq (C.go_mean n _)

end Chain

#print axioms Chain.go_add
#print axioms Chain.go_act
#print axioms Chain.go_mean
#print axioms Chain.contract
end Bounds934
