import ErdosGraph3.SplitDeleteLift

/-!
# Reduction to products of unit masks

The local tests are sufficient at unit mask caps. Rescaling the
singleton product cancels its cap from the middle error. No division
by the means of the masks is required.
-/

noncomputable section
namespace Bounds562.Star.Delete
open Finset SimpleGraph Real
open scoped Classical

open Split

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

variable [Fintype I] [Fintype X] {S : I → Law X}

omit [DecidableEq I] [Fintype I] [Fintype X] in
theorem Local.unit (t : Local e k f A) :
    ∃ h, Local e k h 1 ∧ ∀ x, f x = A*h x := by
  induction t with
  | @atom a f A m n s b =>
    by_cases v : 0 < A
    · refine ⟨fun x => f x / A,Local.atom m n ?_ ?_,?_⟩
      · exact fun x y d => congrArg (· / A) (s x y d)
      · exact ⟨zero_le_one,fun x => ⟨div_nonneg (b.2 x).1 v.le,
          (div_le_iff₀ v).mpr (by simpa using (b.2 x).2)⟩⟩
      intro x
      exact (mul_div_cancel₀ _ v.ne').symm
    · have h := le_antisymm (le_of_not_gt v) b.1
      exact ⟨fun _ => 1, Local.atom m n (fun _ _ _ => rfl)
        ⟨zero_le_one,fun _ => ⟨zero_le_one,le_rfl⟩⟩,fun x => by
          rw [mul_one]; exact (b.2 x).2.antisymm (h.trans_le (b.2 x).1)⟩
  | mul l r ih jh =>
    obtain ⟨a,ma,p⟩ := ih
    obtain ⟨b,mb,q⟩ := jh
    have h := ma.mul mb
    rw [one_mul] at h
    exact ⟨_,h,fun x => by simp only [p,q]; ring⟩

theorem Triple.of_unit (t : ∀ f g, Local e 1 f 1 → Local e 2 g 1 →
    integral S (fun x => f x * g x * K x * F x) ≤
      p * integral S (fun x => f x * g x * K x) + η*integral S f + ε) :
    Triple S e K F p η ε := by
  intro f g A B u v
  obtain ⟨a,i,h⟩ := u.unit
  obtain ⟨b,j,l⟩ := v.unit
  have m := mul_le_mul_of_nonneg_left (t a b i j) (mul_nonneg u.bound.1 v.bound.1)
  have hf : f = fun x => A*a x := funext h
  have hg : g = fun x => B*b x := funext l
  rw [hf,hg]
  have q (x : I → X) : A*a x*(B*b x)*K x*F x = A*B*(a x*b x*K x*F x) := by ring
  have r (x : I → X) : A*a x*(B*b x)*K x = A*B*(a x*b x*K x) := by ring
  simp only [q]
  simp only [integral,r,left]
  unfold integral at m
  linarith only [m]

#print axioms Local.unit
#print axioms Triple.of_unit
end Bounds562.Star.Delete
