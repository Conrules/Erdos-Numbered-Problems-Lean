import ErdosGraph3.CubeShapeContinuity

/-!
# Two draws from a uniformly random labeling

Choose a label independently and uniformly at each index.
Exchanging one label with a fresh one is a bijection. This
proves the one- and two-point marginal laws by finite sums.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rate

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] [DecidableEq A]

def flat (X : Type*) [Fintype X] [Nonempty X] : Bounds934.Law X where
  mass _ := (Fintype.card X : ℝ)⁻¹
  nn _ := by positivity
  total := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

omit [Nonempty B] [DecidableEq A] in
theorem average_sum (L : Bounds934.Law B) (f : A → B → ℝ) :
    L.E (fun x => ∑ i, f i x) = ∑ i, L.E (f i) := by
  simp only [Bounds934.Law.E,mul_sum]
  rw [sum_comm]

def renew (i : A) (z : (A → B) × B) := (Function.update z.1 i z.2,z.1 i)

omit [Fintype A] [Fintype B] [Nonempty B] in
theorem renew_twice (i : A) : Function.Involutive (@renew A B _ i) := by
  rintro ⟨a,t⟩
  simp [renew]

theorem fresh (i : A) (g : (A → B) → ℝ) :
    (flat (A → B)).E (fun a => (flat B).E (fun t => g (Function.update a i t))) =
      (flat (A → B)).E g := by
  let m := (Fintype.card (A → B):ℝ)⁻¹
  let n := (Fintype.card B:ℝ)⁻¹
  have u := Equiv.sum_comp (Function.Involutive.toPerm _ (renew_twice (B := B) i))
    (fun z => m * (n * g z.1))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at u
  have v : (flat (A → B)).E (fun a => (flat B).E (fun _ => g a)) = (flat (A → B)).E g :=
    (flat _).congr fun a => (flat _).const _
  refine Eq.trans ?_ v
  simp only [Bounds934.Law.E,mul_sum]
  exact u

theorem single (i : A) (g : B → ℝ) :
    (flat (A → B)).E (fun a => g (a i)) = (flat B).E g := by
  rw [← fresh i (fun a => g (a i))]
  simp only [Function.update_self,(flat _).const]

theorem two {i j : A} (e : i ≠ j) (g : B → B → ℝ) :
    (flat (A → B)).E (fun a => g (a i) (a j)) = (flat B).J g := by
  rw [← fresh j (fun a => g (a i) (a j))]
  simp only [Function.update_of_ne e,Function.update_self]
  exact single i (fun u => (flat B).E (g u))

end Rate

#print axioms Rate.renew_twice
#print axioms Rate.fresh
#print axioms Rate.single
#print axioms Rate.two
end Bounds86
