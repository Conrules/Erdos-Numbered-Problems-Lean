import ErdosGraph3.CubeFoldSymmetry

/-!
# The exact ratio between the two fibers

For each residual state separately, there are p ordinary
inputs for each marked input. Removing this coordinate gives
another reversible distribution, allowing repeated summation.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Fold

open Bounds86.Weights Bounds86.Signing

variable {w v : List ℕ} {m n p q : ℕ}

variable {α : Type} {A : Action α} {C : Word → Bool}

variable {β : Type} [Fintype β] {c : β → Bool × α}

def Null (A : Action α) := ∀ x, A (fun _ => 0) x = 0

theorem null_axis (m : ℕ) : Null (axis m) := by intro x; simp [axis]

theorem Null.side (h : Null A) (p : ℕ) : Null (Fold.side p A) := by
  intro x
  simp [Fold.side,h _]

def lo (F : α → ℤ) (x : Bool × α) : ℤ := if x.1 then 0 else F x.2
def hi (F : α → ℤ) (x : Bool × α) : ℤ := if x.1 then F x.2 else 0

theorem Reversible.ratio (h : Reversible c (side p A)) (z : Null A) (F : α → ℤ) :
    ∑ x, lo F (c x) = p * ∑ x, hi F (c x) := by
  have a (x : Bool × α) : lo F x * side p A (hi (fun _ => 1)) x = lo F x := by
    rcases x with ⟨_|_,i⟩ <;> simp [lo,hi,side,z i]
  have b (x : Bool × α) : side p A (lo F) x * hi (fun _ => 1) x = p*hi F x := by
    rcases x with ⟨_|_,i⟩ <;> simp [lo,hi,side,z i]
  simpa only [a,b,mul_sum] using h (lo F) (hi (fun _ => 1))

theorem Reversible.down (h : Reversible c (side p A)) (z : Null A) :
    Reversible (fun x => (c x).2) A := by
  intro F G
  have a (x : Bool × α) :
      hi F x * side p A (hi G) x = -hi (fun i => F i * A G i) x := by
    rcases x with ⟨_|_,i⟩ <;> simp [hi,side]
  have b (x : Bool × α) :
      side p A (hi F) x * hi G x = -hi (fun i => A F i * G i) x := by
    rcases x with ⟨_|_,i⟩ <;> simp [hi,side]
  have t := h (hi F) (hi G)
  simp only [a,b,sum_neg_distrib,neg_inj] at t
  have d (H : α → ℤ) : ∑ x, H (c x).2 = ((p:ℤ)+1) * ∑ x, hi H (c x) := by
    have w (x : Bool × α) : H x.2 = lo H x + hi H x := by
      cases e : x.1 <;> simp [lo,hi,e]
    simp_rw [w]
    rw [sum_add_distrib,h.ratio z,add_mul,one_mul]
  exact (d (fun i => F i * A G i)).trans
    ((congrArg (((p:ℤ)+1)*·) t).trans (d (fun i => A F i * G i)).symm)

def reduce (p : ℕ) (H : Bool × α → ℤ) (i : α) := p*H (false,i)+H (true,i)

theorem Reversible.sum (h : Reversible c (side p A)) (z : Null A) (H : Bool × α → ℤ) :
    ((p:ℤ)+1) * ∑ x, H (c x) = ∑ x, reduce p H (c x).2 := by
  let D := fun i => H (true,i)-H (false,i)
  have e (x : Bool × α) : reduce p H x.2 = ((p:ℤ)+1)*H x + lo D x - p*hi D x := by
    rcases x with ⟨_|_,i⟩ <;> simp [reduce,D,lo,hi] <;> ring
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,h.ratio z,add_sub_cancel_right]

end Fold

#print axioms Fold.Reversible.ratio
#print axioms Fold.Reversible.down
#print axioms Fold.Reversible.sum
end Bounds86
