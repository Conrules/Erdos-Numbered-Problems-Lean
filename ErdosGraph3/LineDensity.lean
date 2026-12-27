import ErdosGraph3.LineIter

/-!
# Commuting densities for exact-length walks

A length parameter equal to zero in kernel denotes one step.
The predicate Realizes records the actual number of steps.
This convention avoids defining a density of the identity on
vertices of zero stationary mass.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

namespace Density
variable {C : Chain V} (W : Density C)

def Realizes (k : ℕ) := ∀ (f : V → ℝ) (x : V),
  C.go k f x = C.a.E fun y => W.K x y*f y

theorem next_row (x : V) : C.a.E (C.move W.K x) = 1 := by
  change C.a.E (fun y => (C.step x).E (fun z => W.K z y)) = 1
  rw [C.a.commute (C.step x)]
  simp only [W.steady,Law.const]

theorem move_right (x y : V) :
    C.move W.K x y = (C.step y).E (W.K x) := by
  rw [W.commute x y]
  exact (C.step y).congr fun z => W.rev z x

theorem next_commute (x y : V) :
    C.move (C.move W.K) x y = C.move (C.move W.K) y x := by
  change (C.step x).E (fun z => C.move W.K z y) =
    (C.step y).E (fun t => C.move W.K t x)
  simp_rw [W.move_right]
  rw [(C.step x).commute (C.step y)]
  exact (C.step y).congr fun t => (C.step x).congr fun z => W.rev z t

def next : Density C :=
  ⟨C.move W.K,W.commute,W.next_row,W.next_commute⟩

theorem realizes_next {k : ℕ} (h : W.Realizes k) : W.next.Realizes (k+1) := by
  intro f x
  rw [C.go_next,Chain.act]
  rw [(C.step x).congr (h f)]
  rw [(C.step x).commute C.a]
  exact C.a.congr fun y => (C.step x).right _ _

end Density

namespace Chain
variable (C : Chain V)

def single : Density C := ⟨C.w,C.sym,C.row,C.K_sym⟩

def kernel : ℕ → Density C
  | 0 => C.single
  | n+1 => (kernel n).next

theorem kernel_zero : (C.kernel 0).K = C.w := rfl

theorem kernel_succ (n : ℕ) : (C.kernel (n+1)).K = C.move (C.kernel n).K := rfl

theorem realizes (n : ℕ) : (C.kernel n).Realizes (n+1) := by
  induction n with
  | zero => exact fun f x => C.step_E x f
  | succ n ih => exact (C.kernel n).realizes_next ih

theorem kernel_nn (n : ℕ) (x y : V) : 0 ≤ (C.kernel n).K x y := by
  induction n generalizing x with
  | zero => exact C.nn x y
  | succ n ih => exact (C.step x).nnE ih

end Chain

#print axioms Density.realizes_next
#print axioms Chain.realizes
#print axioms Chain.kernel_nn
end Bounds934
