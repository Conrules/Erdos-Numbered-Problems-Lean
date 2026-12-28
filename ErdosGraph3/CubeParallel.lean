import ErdosGraph3.CubeBright
import ErdosGraph3.CubeScore

/-!
# The two directional double-edge events of a square

At a pair of axes i,j, simultaneous occurrences of the parallel
edge pair in each direction make a full square. If a query family
ignores j, its conditional double-edge probability in direction
i majorizes the corresponding projection of any signed rule
restricted to a j-invariant set.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {i j : V} {X D : Finset V → Prop}
  {L : Finset (Finset V)}

def twin (f : Rules V) (i j : V) (x : Finset V) :=
  ind (f i x = 1 ∧ f i (toggle j x) = 1)

def restricted (X : Finset V → Prop) (f : Rules V) (i : V) (x : Finset V) :=
  ind (X x) * sign (f i x)

omit [LinearOrder V] in
theorem restricted_sq (X : Finset V → Prop) (f : Rules V) (i : V) (x : Finset V) :
    restricted X f i x ^ 2 ≤ 1 := by
  unfold restricted ind sign
  split_ifs <;> norm_num

omit [LinearOrder V] in
theorem restricted_le (X : Finset V → Prop) (f : Rules V) (i : V) (x : Finset V) :
    restricted X f i x ≤ ind (X x) :=
  mul_le_of_le_one_right (ind_nn _) (sign_le _)

theorem restricted_two (a : FlatAt j X) (f : Rules V) (i : V) (x : Finset V) :
    restricted X f i x + restricted X f i (toggle j x) ≤ 2 * twin f i j x := by
  unfold restricted twin
  rw [propext (a x)]
  by_cases t : X x
  · by_cases u : f i x = 1 <;> by_cases v : f i (toggle j x) = 1 <;>
      norm_num [ind,sign,t,u,v]
  · rw [show ind (X x) = 0 from if_neg t,zero_mul,zero_mul,add_zero]
    exact mul_nonneg (by norm_num) (ind_nn _)

variable [Fintype V]

def prob (X : Finset V → Prop) := (uniform V).E (fun x => ind (X x))

def crossRate (f : Rules V) (i j : V) (L : Finset (Finset V)) :=
  (uniform V).E (fun x => twin f j i x * proj L (twin f i j) x)

theorem weighted_twin (a : FlatAt j X) (f : Rules V) (i : V)
    {w : Finset V → ℝ} (p : ∀ x, 0 ≤ w x) (h : ∀ x, w (toggle j x) = w x) :
    (uniform V).E (fun x => w x * restricted X f i x) ≤
    (uniform V).E (fun x => w x * twin f i j x) := by
  let u (x : Finset V) := w x * restricted X f i x
  have b (x : Finset V) : u x + u (toggle j x) ≤ 2 * (w x * twin f i j x) := by
    unfold u
    rw [h,← mul_add,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (restricted_two a f i x) (p x)
  have t := (uniform V).mono b
  rw [(uniform V).add,mean_toggle,(uniform V).left] at t
  change (uniform V).E u ≤ _
  linarith only [t]

theorem projected_twin (c : ClosedMasks L) (e : Avoids L j) (a : FlatAt j X)
    (f : Rules V) (i : V) (x : Finset V) :
    proj L (restricted X f i) x ≤ proj L (twin f i j) x := by
  have z (y : Finset V) : kernel L x (toggle j y) = kernel L x y :=
    sum_congr rfl fun _ u => by rw [e.agree y _ u]
  have v := weighted_twin a f i (c.nn x) z
  rw [projection,projection]
  simpa only [mul_comm (kernel L x _)] using v

theorem projected_twin_nn (c : ClosedMasks L) (f : Rules V) (i j : V) (x : Finset V) :
    0 ≤ proj L (twin f i j) x := by
  rw [projection]
  exact (uniform V).nnE fun _ => mul_nonneg (ind_nn _) (c.nn _ _)

#print axioms weighted_twin
#print axioms projected_twin
end Bounds86
