import ErdosGraph3.FiveVerify

/-!
# Regular integer weights

There are m colours. For every pair including a loop the total weight
is m. For each fixed first vertex and colour, the sum over the second
vertex is n. These conditions permit independent sampling of the slots.
-/

namespace Bounds811.Five
open Finset
variable {m : ℕ} {V : Type*} [Fintype V]

abbrev Triple (A : Type*) := A × A × A
abbrev Labels (m : ℕ) := Triple (C m) × Triple (C m) × Triple (C m) × C m
abbrev Slots (V : Type*) := V × V × V × V × V
abbrev Func (m : ℕ) := Labels m → ℤ

structure Weights (m : ℕ) (V : Type*) [Fintype V] where
  w : V → V → C m → ℤ
  nonneg : ∀ x y i, 0 ≤ w x y i
  symm : ∀ x y i, w x y i = w y x i
  unit : ∀ x y, ∑ i, w x y i = m
  regular : ∀ x i, ∑ y, w x y i = Fintype.card V

def read9 (F : C m → C m → C m → C m → C m → C m → C m → C m → C m → ℤ) :
    Func m
  | ((a,b,c),(d,e,f),(g,h,i),_) => F a b c d e f g h i

def read10 (F : C m → C m → C m → C m → C m → C m → C m → C m → C m → C m → ℤ) :
    Func m
  | ((a,b,c),(d,e,f),(g,h,i),j) => F a b c d e f g h i j

def indicator : Func m
  | ((a,b,c),(d,e,f),_,_) => rain a b c d e f

def plus (F G : Func m) : Func m := fun l => F l + G l

namespace Weights
variable (W : Weights m V)

def triangle (x y z : V) : Triple (C m) → ℤ
  | (a,b,c) => W.w x y a * W.w x z b * W.w y z c

def column (x y z t : V) : Triple (C m) → ℤ
  | (a,b,c) => W.w x t a * W.w y t b * W.w z t c

def weight : Slots V → Labels m → ℤ
  | (x,y,z,u,v),(s,p,q,j) =>
    W.triangle x y z s * W.column x y z u p * W.column x y z v q * W.w u v j

def total (F : Func m) : ℤ := ∑ v, ∑ l, W.weight v l * F l

theorem triangle_nonneg (x y z : V) (s : Triple (C m)) : 0 ≤ W.triangle x y z s := by
  rcases s with ⟨a,b,c⟩
  exact mul_nonneg (mul_nonneg (W.nonneg _ _ _) (W.nonneg _ _ _)) (W.nonneg _ _ _)

theorem column_nonneg (x y z t : V) (s : Triple (C m)) : 0 ≤ W.column x y z t s := by
  rcases s with ⟨a,b,c⟩
  exact mul_nonneg (mul_nonneg (W.nonneg _ _ _) (W.nonneg _ _ _)) (W.nonneg _ _ _)

theorem weight_nonneg (v : Slots V) (l : Labels m) : 0 ≤ W.weight v l := by
  rcases v with ⟨x,y,z,u,v⟩
  rcases l with ⟨s,p,q,j⟩
  exact mul_nonneg (mul_nonneg (mul_nonneg (W.triangle_nonneg _ _ _ _)
    (W.column_nonneg _ _ _ _ _)) (W.column_nonneg _ _ _ _ _)) (W.nonneg _ _ _)

theorem triangle_sum (x y z : V) : ∑ s, W.triangle x y z s = (m:ℤ)^3 := by
  simp only [Fintype.sum_prod_type,triangle, ← mul_sum, W.unit, ← sum_mul]
  ring

theorem column_sum (x y z u : V) : ∑ p, W.column x y z u p = (m:ℤ)^3 := by
  simp only [Fintype.sum_prod_type,column, ← mul_sum, W.unit, ← sum_mul]
  ring

theorem weight_sum (v : Slots V) : ∑ l, W.weight v l = (m:ℤ)^10 := by
  rcases v with ⟨x,y,z,u,v⟩
  unfold Labels
  simp only [Fintype.sum_prod_type,weight, ← mul_sum,W.unit, ← sum_mul,
    W.triangle_sum,W.column_sum]
  ring

theorem total_one : W.total (fun _ => 1) = (m:ℤ)^10*(Fintype.card V:ℤ)^5 := by
  simp only [total,mul_one,W.weight_sum,sum_const,card_univ,nsmul_eq_mul,
    Slots,Fintype.card_prod,Nat.cast_mul]
  ring

theorem total_plus (F G : Func m) : W.total (plus F G) = W.total F + W.total G := by
  simp only [total,plus,mul_add,sum_add_distrib]

theorem total_perm {F G : Func m} (π : Equiv.Perm (Slots V)) (σ : Equiv.Perm (Labels m))
    (read : ∀ l, G l = F (σ l))
    (preserve : ∀ v l, W.weight v l = W.weight (π v) (σ l)) :
    W.total G = W.total F := by
  refine Fintype.sum_equiv π _ _ fun v => Fintype.sum_equiv σ _ _ fun l => ?_
  rw [preserve,read]

end Weights
end Bounds811.Five
