import ErdosGraph3.FourGram
import ErdosGraph3.FourPointwise

/-!
# Integer weights on coloured tuples

Slots are independent. Each edge has total weight 11 and each colour
has weight n at each vertex. Sampling with replacement admits exactly
these identities, including for small colour degrees.
-/

namespace Bounds811.Four
open Finset
variable {V : Type*} [Fintype V]

structure Weights (V : Type*) [Fintype V] where
  w : V → V → C → ℤ
  nonneg : ∀ x y a, 0 ≤ w x y a
  symm : ∀ x y a, w x y a = w y x a
  unit : ∀ x y, ∑ a, w x y a = 11
  regular : ∀ x a, ∑ y, w x y a = Fintype.card V

abbrev Quad (V : Type*) := V × V × V × V
abbrev Label := C × Col × Col × C

def read (F : Form) : Label → ℤ
  | (a,(b,d),(c,e),f) => F a b c d e f

namespace Weights
variable (W : Weights V)

def weight : Quad V → Label → ℤ
  | (x,y,z,t), (a,(b,d),(c,e),f) =>
    W.w x y a * W.w x z b * W.w x t c * W.w y z d * W.w y t e * W.w z t f

def hist (l : Label) : ℤ := ∑ v, W.weight v l
def total (F : Form) : ℤ := ∑ l, W.hist l * read F l

theorem weight_nonneg (v : Quad V) (l : Label) : 0 ≤ W.weight v l := by
  rcases v with ⟨x,y,z,t⟩
  rcases l with ⟨a,⟨b,d⟩,⟨c,e⟩,f⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (W.nonneg _ _ _) (W.nonneg _ _ _)) (W.nonneg _ _ _)) (W.nonneg _ _ _))
    (W.nonneg _ _ _)) (W.nonneg _ _ _)

theorem total_plus (F G : Form) :
    W.total (plus F G) = W.total F + W.total G := by
  simp only [total,read,plus,mul_add,sum_add_distrib]

theorem total_perm {F G : Form} (π : Equiv.Perm (Quad V)) (σ : Equiv.Perm Label)
    (hr : ∀ l, read G l = read F (σ l))
    (h : ∀ v l, W.weight v l = W.weight (π v) (σ l)) : W.total G = W.total F := by
  refine Fintype.sum_equiv σ _ _ fun l => ?_
  rw [hr]
  exact congrArg (fun v => v * read F (σ l)) (Fintype.sum_equiv π _ _ fun v => h v l)

theorem total_left (F : Form) : W.total (left F) = W.total F := by
  let π : Equiv.Perm (Quad V) := Equiv.mk
    (fun (x,y,z,t) => (y,x,z,t)) (fun (x,y,z,t) => (y,x,z,t))
    (fun _ => rfl) (fun _ => rfl)
  let σ : Equiv.Perm Label := Equiv.mk
    (fun (a,(b,d),(c,e),f) => (a,(d,b),(e,c),f))
    (fun (a,(b,d),(c,e),f) => (a,(d,b),(e,c),f))
    (fun _ => rfl) (fun _ => rfl)
  apply W.total_perm π σ (fun _ => rfl)
  rintro ⟨x,y,z,t⟩ ⟨a,⟨b,d⟩,⟨c,e⟩,f⟩
  dsimp [π,σ,weight]
  rw [W.symm x y a]
  ring

theorem total_right (F : Form) : W.total (right F) = W.total F := by
  let π : Equiv.Perm (Quad V) := Equiv.mk
    (fun (x,y,z,t) => (x,y,t,z)) (fun (x,y,z,t) => (x,y,t,z))
    (fun _ => rfl) (fun _ => rfl)
  let σ : Equiv.Perm Label := Equiv.mk
    (fun (a,(b,d),(c,e),f) => (a,(c,e),(b,d),f))
    (fun (a,(b,d),(c,e),f) => (a,(c,e),(b,d),f))
    (fun _ => rfl) (fun _ => rfl)
  apply W.total_perm π σ (fun _ => rfl)
  rintro ⟨x,y,z,t⟩ ⟨a,⟨b,d⟩,⟨c,e⟩,f⟩
  dsimp [π,σ,weight]
  rw [W.symm z t f]
  ring

theorem total_mid (F : Form) : W.total (mid F) = W.total F := by
  let π : Equiv.Perm (Quad V) := Equiv.mk
    (fun (x,y,z,t) => (x,z,y,t)) (fun (x,y,z,t) => (x,z,y,t))
    (fun _ => rfl) (fun _ => rfl)
  let σ : Equiv.Perm Label := Equiv.mk
    (fun (a,(b,d),(c,e),f) => (b,(a,d),(c,f),e))
    (fun (a,(b,d),(c,e),f) => (b,(a,d),(c,f),e))
    (fun _ => rfl) (fun _ => rfl)
  apply W.total_perm π σ (fun _ => rfl)
  rintro ⟨x,y,z,t⟩ ⟨a,⟨b,d⟩,⟨c,e⟩,f⟩
  dsimp [π,σ,weight]
  rw [W.symm y z d]
  ring

theorem total_orders (F : Form) : W.total (allOrders F) = 24 * W.total F := by
  simp only [allOrders,eight,four,twice,turn,total_plus,total_mid,total_left,total_right]
  ring

theorem certificate_upper :
    24*W.total score ≤ 74197200*W.total rainbow := by
  rw [← W.total_orders]
  unfold total
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (pointwise _ _ _ _ _ _) (sum_nonneg (fun v _ => W.weight_nonneg v l))

end Weights
end Bounds811.Four
