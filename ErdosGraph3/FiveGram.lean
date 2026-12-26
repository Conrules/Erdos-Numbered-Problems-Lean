import ErdosGraph3.FiveWeights
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Positive semidefinite kernels from the palette vectors

For each triangle fix the colours a,b,c. To each further vertex attach a
column p of three edge colours. The weighted sum over two independently
sampled columns is a sum of ordinary integer squares.
-/

namespace Bounds811.Five
open Finset
variable {m : ℕ}

abbrev Tri (m : ℕ) := Triple (C m)
abbrev Form (m : ℕ) := Tri m → Tri m → Tri m → ℤ

def lift (B : Form m) : Func m
  | (s,p,q,_) => B s p q

def quadratic (B : Form m) (s : Tri m) (g : Tri m → ℤ) :=
  ∑ p, ∑ q, g p * g q * B s p q

namespace Atlas
variable (D : Atlas m)

def gram : Form m
  | (a,b,c),(d,e,f),(g,h,i) => D.pair a b c d e f g h i

def adjust : Form m
  | (a,b,c),(d,e,f),(g,_,_) => D.price a b c d e f g

private theorem square_sum {A : Type*} [Fintype A] (v : A → ℕ) (g : A → ℤ) :
    0 ≤ ∑ p, ∑ q, g p * g q * Pack.dot (v p) (v q) := by
  let t := fun p i => g p * Pack.coord (v p) i
  have e : ∀ p q, g p * g q * Pack.dot (v p) (v q) =
      ∑ i ∈ range Pack.length, t p i * t q i := by
    intro p q
    rw [Pack.dot_eq,mul_sum]
    exact sum_congr rfl (fun _ _ => by unfold t; ring)
  have f : ∀ p, ∑ q, ∑ i ∈ range Pack.length, t p i * t q i =
      ∑ i ∈ range Pack.length, ∑ q, t p i * t q i := fun p => sum_comm
  simp_rw [e,f]
  rw [sum_comm]
  refine sum_nonneg fun i _ => ?_
  rw [← sum_mul_sum]
  exact mul_self_nonneg _

theorem gram_nonneg (s : Tri m) (g : Tri m → ℤ) : 0 ≤ quadratic D.gram s g := by
  rcases s with ⟨a,b,c⟩
  let v := fun (t : C m) (p : Tri m) => D.vec a b c p.1 p.2.1 p.2.2 t
  have e : ∀ p q, D.gram (a,b,c) p q = ∑ t, Pack.dot (v t p) (v t q) := by
    rintro ⟨d,e,f⟩ ⟨g,h,i⟩
    exact addAll_eq _
  have f : ∀ p, ∑ q, ∑ t, g p * g q * Pack.dot (v t p) (v t q) =
      ∑ t, ∑ q, g p * g q * Pack.dot (v t p) (v t q) := fun p => sum_comm
  unfold quadratic
  simp_rw [e,mul_sum,f]
  rw [sum_comm]
  exact sum_nonneg fun t _ => square_sum (v t) g

end Atlas
namespace Weights
variable {V : Type*} [Fintype V] (W : Weights m V)

def profile (x y z : V) (p : Tri m) := ∑ t, W.column x y z t p

theorem fixed_first (x y z : V) (i : C m) :
    ∑ p : C m × C m, W.profile x y z (i,p) = (Fintype.card V:ℤ) * (m:ℤ)^2 := by
  unfold profile
  rw [sum_comm]
  simp only [Fintype.sum_prod_type,column,← mul_sum,W.unit,← sum_mul,W.regular]
  ring

theorem adjustment_zero {D : Atlas m} {den : ℤ} (ok : D.Valid den)
    (s : Tri m) (x y z : V) : quadratic D.adjust s (W.profile x y z) = 0 := by
  rcases s with ⟨a,b,c⟩
  refine sum_eq_zero ?_
  rintro ⟨d,e,f⟩ _
  rw [Fintype.sum_prod_type]
  have h : ∀ i, ∑ p : C m × C m, W.profile x y z (d,e,f) * W.profile x y z (i,p) *
      D.adjust (a,b,c) (d,e,f) (i,p) =
      W.profile x y z (d,e,f) * ((Fintype.card V:ℤ) * (m:ℤ)^2) * D.price a b c d e f i := by
    intro i
    change ∑ p : C m × C m, W.profile x y z (d,e,f) * W.profile x y z (i,p) *
      D.price a b c d e f i = _
    rw [← sum_mul,← mul_sum,W.fixed_first]
  simp_rw [h]
  rw [← mul_sum,ok.1,mul_zero]

theorem last_sum (s p q : Tri m) :
    ∑ j, ∑ v : Slots V, W.weight v (s,p,q,j) =
      ∑ x, ∑ y, ∑ z, (m:ℤ)*W.triangle x y z s * (W.profile x y z p * W.profile x y z q) := by
  rw [sum_comm]
  have e : ∀ x y z u v, ∑ j, W.weight (x,y,z,u,v) (s,p,q,j) =
      (m:ℤ)*W.triangle x y z s * (W.column x y z u p * W.column x y z v q) := by
    intro x y z u v
    simp only [weight, ← mul_sum, W.unit]
    ring
  simp only [Fintype.sum_prod_type,e,profile,sum_mul_sum]
  simp only [mul_sum]

theorem total_lift (B : Form m) :
    W.total (lift B) =
      ∑ s, ∑ x, ∑ y, ∑ z, (m:ℤ)*W.triangle x y z s * quadratic B s (W.profile x y z) := by
  unfold total
  rw [sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  have e : ∀ p q, ∑ j, ∑ v, W.weight v (s,p,q,j) * lift B (s,p,q,j) =
      ∑ x, ∑ y, ∑ z, (m:ℤ)*W.triangle x y z s *
        (W.profile x y z p * W.profile x y z q * B s p q) := by
    intro p q
    change ∑ j, ∑ v, W.weight v (s,p,q,j) * B s p q = _
    simp only [← sum_mul]
    rw [W.last_sum]
    simp only [sum_mul,mul_assoc]
  have f : ∀ p, ∑ v : Tri m × C m, ∑ a, W.weight a (s,p,v) * lift B (s,p,v) =
      ∑ q, ∑ x, ∑ y, ∑ z, (m:ℤ)*W.triangle x y z s *
        (W.profile x y z p * W.profile x y z q * B s p q) := by
    intro p
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun q _ => e p q
  simp_rw [f]
  let t := fun (u : Tri m × Tri m) (r : Triple V) =>
    (m:ℤ) * W.triangle r.1 r.2.1 r.2.2 s *
     (W.profile r.1 r.2.1 r.2.2 u.1 * W.profile r.1 r.2.1 r.2.2 u.2 * B s u.1 u.2)
  have z : ∑ u, ∑ r, t u r = ∑ r, ∑ u, t u r := sum_comm
  simp only [Fintype.sum_prod_type,t] at z
  simp only [quadratic,mul_sum,Fintype.sum_prod_type]
  exact z

theorem total_adjust {D : Atlas m} {den : ℤ} (ok : D.Valid den) :
    W.total (lift D.adjust) = 0 := by
  rw [W.total_lift]
  simp only [W.adjustment_zero ok,mul_zero,sum_const_zero]

theorem total_gram (D : Atlas m) : 0 ≤ W.total (lift D.gram) := by
  rw [W.total_lift]
  exact sum_nonneg fun s _ => sum_nonneg fun x _ => sum_nonneg fun y _ => sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (by positivity) (W.triangle_nonneg _ _ _ _)) (D.gram_nonneg s _)

#print axioms total_gram
#print axioms total_adjust
end Weights
end Bounds811.Five
