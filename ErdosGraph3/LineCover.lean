import ErdosGraph3.LineScreen

/-!
# A two-edge covering inequality

Fix a vertex x and a transition y to v, both ends of which are
outside its two-step support. Every transition from x must
land in the support of y or v. Average in both orientations.
-/

noncomputable section
namespace Bounds934
open Finset
open scoped Classical

theorem Chain.step_le {V : Type*} [Fintype V] (C : Chain V) (x : V)
    {f g : V → ℝ} (le : ∀ y, 0 < C.w x y → f y ≤ g y) :
    (C.step x).E f ≤ (C.step x).E g := by
  rw [C.step_E,C.step_E]
  apply C.a.mono
  intro y
  rcases (C.nn x y).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (le y h) h.le

namespace Screen
variable {V : Type*} [Fintype V] {C : Chain V} {r : ℝ} {W : Density C} (B : Screen C r W)

def stripe (x y v : V) :=
  (1-B.S x y) * (2*B.L x y-1) * (1-B.S x v)

def test (x y : V) :=
  (1-B.S x y) * (2*B.L x y-1) * (1-B.L y x)

def G (x y : V) := (1/2 : ℝ)*(B.test x y+B.test y x)

theorem outside (x y v : V) (hv : 0 < C.w y v)
    (hy : B.S x y = 0) (hz : B.S x v = 0) :
    1 ≤ B.L x y + B.L x v := by
  have he := C.step_le x (f := fun _ => 1)
    (g := fun u => B.S u y + B.S u v) fun u hu => by
      have := B.cover x u y v hu hv
      rwa [hy,hz,zero_add,zero_add] at this
  rwa [Law.const,Law.add] at he

theorem stripe_sum (x y v : V) (hv : 0 < C.w y v) :
    0 ≤ B.stripe x y v + B.stripe x v y := by
  unfold stripe
  rcases B.binary x y with h|h
  · rcases B.binary x v with k|k
    · rw [h,k]
      linarith only [B.outside x y v hv h k]
    simp [k]
  simp [h]

theorem stripe_mean (x y : V) :
    (C.step y).E (B.stripe x y) = B.test x y := by
  change (C.step y).E (fun v =>
    (1-B.S x y) * (2*B.L x y-1) * (1-B.S x v)) = _
  rw [Law.left,Law.sub,Law.const,test]
  rw [(C.step y).congr (f := B.S x) (g := fun v => B.S v x)
    (fun v => B.sym x v)]
  rfl

theorem test_nn (x : V) : 0 ≤ C.a.E (B.test x) := by
  have face (y : V) := C.step_le y (f := fun _ => 0)
    (g := fun v => B.stripe x y v + B.stripe x v y)
    (fun v hv => B.stripe_sum x y v hv)
  have both := C.a.mono face
  simp only [Law.const,Law.add] at both
  have eq := C.edge_reverse (B.stripe x)
  rw [← eq,C.a.congr (B.stripe_mean x)] at both
  linarith only [both]

theorem G_nn : 0 ≤ C.a.J B.G := by
  have base : 0 ≤ C.a.J B.test := C.a.nnE B.test_nn
  change 0 ≤ C.a.J (fun x y => (1/2:ℝ)*(B.test x y+B.test y x))
  rw [Law.jleft,Law.jadd,← C.a.jswap B.test]
  linarith only [base]

theorem G_formula (x y : V) :
    B.G x y = (1-B.S x y) *
      (3*((B.L x y+B.L y x)/2) - 1 - 2*B.L x y*B.L y x) := by
  unfold G test
  rw [B.sym y x]
  ring

end Screen

#print axioms Screen.G_nn
#print axioms Screen.G_formula
end Bounds934
