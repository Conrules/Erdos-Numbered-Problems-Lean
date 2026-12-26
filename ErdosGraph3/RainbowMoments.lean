import ErdosGraph3.RainbowRotation

/-!
# Off-diagonal moments of common-colour counts

Write L(x,y) for the number of other vertices z with c(x,z)=c(y,z).
Use ordered distinct pairs throughout. The mean of T = L+1 is exactly d.
Keeping the contribution of x=y in the four-walk identity gives an
explicit finite-order correction in the second moment.
-/

noncomputable section
namespace Bounds811
open Finset
open scoped Classical
variable {A V : Type*} [Fintype V] [Fintype A] {c : V → V → A} {d : ℕ}

def offsum (f : V → V → ℝ) : ℝ := ∑ x, ∑ y ∈ univ.erase x, f x y

def T (c : V → V → A) (x y : V) : ℝ := (agreement c x y:ℝ)+1

def credit (c : V → V → A) (x y : V) : ℝ :=
  energy (walks c x y)-(agreement c x y:ℝ)^2

theorem offsum_split (f : V → V → ℝ) :
    offsum f + (∑ x, f x x) = ∑ x, ∑ y, f x y := by
  unfold offsum
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => sum_erase_add _ _ (mem_univ _)

theorem offsum_mono {f g : V → V → ℝ} (le : ∀ x y, x ≠ y → f x y ≤ g x y) :
    offsum f ≤ offsum g :=
  sum_le_sum fun x _ => sum_le_sum fun y hy => le x y (mem_erase.mp hy).1.symm

theorem offsum_add (f g : V → V → ℝ) :
    offsum (fun x y => f x y + g x y) = offsum f + offsum g := by
  simp only [offsum,sum_add_distrib]

theorem offsum_sub (f g : V → V → ℝ) :
    offsum (fun x y => f x y - g x y) = offsum f - offsum g := by
  simp only [offsum,sum_sub_distrib]

theorem offsum_mul (k : ℝ) (f : V → V → ℝ) :
    offsum (fun x y => k*f x y) = k*offsum f := by
  simp only [offsum,mul_sum]

theorem Balanced.off_const [Nonempty V] (h : Balanced c d) (k : ℝ) :
    offsum (fun _ _ : V => k) = Fintype.card V * (Fintype.card A:ℝ)*d*k := by
  obtain ⟨x⟩ := ‹Nonempty V›
  have e := h.order x
  unfold offsum
  have a : ∀ z : V, #(univ.erase z) = Fintype.card A*d := by
    intro z
    rw [card_erase_of_mem (mem_univ _),card_univ,e]
    omega
  simp only [sum_const,nsmul_eq_mul,a,card_univ,Nat.cast_mul]
  ring

theorem Balanced.off_T [Nonempty V] (h : Balanced c d) :
    offsum (T c) = Fintype.card V * (Fintype.card A:ℝ)*d^2 := by
  unfold T
  rw [offsum_add,h.off_const]
  have e := offsum_split (fun x y => (agreement c x y:ℝ))
  simp only [h.self_agree,h.total,sum_const,nsmul_eq_mul,card_univ] at e
  linarith only [e]

theorem Balanced.off_credit (h : Balanced c d) :
    offsum (credit c) =
      Fintype.card V*(Fintype.card A:ℝ)*((Fintype.card A:ℝ)-1)*d^2 := by
  have e := offsum_split (credit c)
  unfold credit at e ⊢
  simp only [sum_sub_distrib,h.rotate,h.self_agree,h.self_energy,
    sum_const,nsmul_eq_mul,card_univ] at e
  linarith only [e]

theorem local_bound {x y : V} (h : Balanced c d) (he : Even (Fintype.card A))
    (hm : 2 < Fintype.card A) (ne : x ≠ y) (no : ¬ RainbowAt c x y) :
    2*(Fintype.card A:ℝ)*d^2 ≤
      ((Fintype.card A:ℝ)-2)*credit c x y + 4*d*T c x y +
        ((Fintype.card A:ℝ)-3)*T c x y^2 := by
  have a := trace_barrier he hm (by rintro ⟨_,p⟩; exact no (from_matching ne p))
    (support c x y) (h.row x y) (h.col x y)
  rw [complete_trace c ne] at a
  have b := mul_le_mul_of_nonneg_right (completion_bound c ne)
    (sub_nonneg.mpr (show (2:ℝ) ≤ Fintype.card A by exact_mod_cast hm.le))
  unfold credit T
  linarith only [a,b]

theorem agreement_square [Nonempty V] (h : Balanced c d)
    (he : Even (Fintype.card A)) (hm : 2 < Fintype.card A)
    (no : ∀ x y, ¬ RainbowAt c x y) :
    ((Fintype.card A:ℝ)-2)*Fintype.card V*Fintype.card A*d^2*
        (2*d-((Fintype.card A:ℝ)-1)) ≤
      ((Fintype.card A:ℝ)-3)*offsum (fun x y => T c x y ^ 2) := by
  have b := offsum_mono (fun x y ne => local_bound h he hm ne (no x y))
  rw [h.off_const,offsum_add,offsum_add,offsum_mul,offsum_mul,
    offsum_mul,h.off_credit,h.off_T] at b
  linarith only [b]

#print axioms agreement_square
end Bounds811
