import ErdosGraph3.LineTransport
import ErdosGraph3.LineMixed

/-!
# Expansion of the long-time energy

The shifted energy at time j is a linear combination of three
successive even and odd moments starting at time 2j.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

theorem mix_go (j : ℕ) (f : V → ℝ) (x : V) :
    C.go j (C.mix f) x = C.act (C.go j f) x + (1/2)*C.go j f x := by
  change C.go j (fun y => C.act f y + (1/2)*f y) x = _
  rw [C.go_plus,C.go_scale,C.go_act]

theorem go_ray (j : ℕ) (f : V → ℝ) :
    C.ray (C.go j f) = C.moment (2*j+1) f := by
  rw [moment,two_mul,Nat.add_assoc,C.go_add,C.reverse_go,C.go_next,ray]

theorem mix_form (j : ℕ) (f : V → ℝ) :
    C.energy (C.go j (C.mix f)) = C.moment (2*j+2) f +
      C.moment (2*j+1) f + (1/4)*C.moment (2*j) f := by
  have e : C.go j (C.mix f) =
      fun x => C.act (C.go j f) x - (-1/2)*C.go j f x :=
    funext fun x => by rw [C.mix_go]; ring
  rw [e,C.shifted,C.go_ray,← C.go_next,← C.even,← C.even,Nat.mul_succ]
  ring

theorem paired_moments {j k i : ℕ} {W : Density C} (hw : W.Realizes k)
    (hi : 2*j=k+i) (f : V → ℝ) :
    C.energy (C.go j (C.mix f)) =
      (C.form (C.carry (i+2) W.K) f + (1/2)*C.form (C.carry (i+1) W.K) f) +
      (1/2)*(C.form (C.carry (i+1) W.K) f + (1/2)*C.form (C.carry i W.K) f) := by
  rw [C.mix_form,hi,Nat.add_assoc,Nat.add_assoc k i 1,C.carry_form hw,
    C.carry_form hw,C.carry_form hw]
  ring

end Chain

#print axioms Chain.mix_go
#print axioms Chain.mix_form
#print axioms Chain.paired_moments
end Bounds934
