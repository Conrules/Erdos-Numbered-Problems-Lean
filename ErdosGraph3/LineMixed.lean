import ErdosGraph3.LineConvex

/-!
# The shifted walk P + I/2

The tangent for (z+1/2)² z^(2j) at z = 1/2 follows by
applying the scaled even-moment inequality to the shifted
function. The algebra below proves the two auxiliary scalar
inequalities without a spectral representation.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

namespace Chain
variable {V : Type*} [Fintype V] (C : Chain V)

def mix (f : V → ℝ) (x : V) := C.act f x + (1/2)*f x

theorem dot_plus (f g h : V → ℝ) :
    C.dot f (fun x => g x + h x) = C.dot f g + C.dot f h := by
  simp only [dot,mul_add,Law.add]

theorem dot_left (f g : V → ℝ) (r : ℝ) :
    C.dot f (fun x => r*g x) = r*C.dot f g := by
  unfold dot
  rw [← Law.left]
  exact C.a.congr fun _ => mul_left_comm _ _ _

theorem energy_perturb (f h : V → ℝ) :
    C.energy (fun x => f x+h x) = C.energy f + 2*C.dot h f + C.energy h := by
  unfold energy dot
  rw [← Law.left,← Law.add,← Law.add]
  exact C.a.congr fun _ => by ring

theorem ray_perturb (f h : V → ℝ) :
    C.ray (fun x => f x+h x) = C.ray f + 2*C.dot h (C.act f) + C.ray h := by
  have a := (C.reverse f h).trans (C.swap _ _)
  unfold ray dot
  have e (x : V) : C.act (fun z => f z+h z) x =
      C.act f x+C.act h x := (C.step x).add _ _
  simp only [e,add_mul,mul_add,Law.add]
  unfold dot at a
  linarith only [a]

theorem gain_perturb (f h : V → ℝ) :
    C.gain (fun x => f x+h x) =
      C.gain f + 2*C.dot h (C.act f) - C.dot h f + C.gain h := by
  unfold gain
  rw [C.ray_perturb,C.energy_perturb]
  ring

theorem mix_tangent (f : V → ℝ) :
    C.energy f + 2*C.gain f ≤ C.energy (C.mix f) ∧
    C.gain f ≤ C.gain (C.mix f) := by
  let h (x : V) := C.act f x-(1/2)*f x
  have a : C.act f = fun x => h x + (1/2)*f x := funext fun x => by
    unfold h; ring
  have b : C.mix f = fun x => f x+h x := funext fun x => by
    unfold h mix; ring
  have e := C.energy_nn h
  have t := (C.ray_le h).1
  rw [b,C.energy_perturb,C.gain_perturb]
  have l : C.gain f = C.dot h f := by
    rw [gain,ray,a,C.dot_plus,C.dot_left,C.dot_self,C.swap f h]
    ring
  rw [a,C.dot_plus,C.dot_left,C.dot_self,l]
  unfold gain
  constructor <;> linarith only [e,t]

theorem mix_slope (j : ℕ) (f : V → ℝ) :
    C.energy f + (4*j+2)*C.gain f ≤
      4^j*C.energy (C.go j (C.mix f)) := by
  have a := C.slope_sum (C.mix f) j
  obtain ⟨t,h⟩ := C.mix_tangent f
  have b := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) j)
  linarith only [a,t,b]

end Chain

#print axioms Chain.gain_perturb
#print axioms Chain.mix_tangent
#print axioms Chain.mix_slope
end Bounds934
