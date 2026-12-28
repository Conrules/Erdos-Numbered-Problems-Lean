import ErdosGraph3.CubeMean

/-!
# Detecting local defects by sweeping through a face

An event of probability p can occur somewhere on a random parallel
face of dimension m with probability at most 2^m p. The proof
counts each of the 2^m shifts of a uniform base point.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {J : Finset V}

/-- Flip the bits in w. -/
def flips (w x : Finset V) := (x \ w) ∪ (w \ x)

theorem flips_twice (w : Finset V) : Function.Involutive (flips w) := by
  intro x
  ext i
  by_cases h : i ∈ w <;> by_cases u : i ∈ x <;> simp [flips,h,u]

theorem flips_paste (J x y : Finset V) :
    ∃ w ∈ J.powerset, flips w x = paste J y x := by
  let u := paste J y x
  refine ⟨flips x u,mem_powerset.mpr ?_,?_⟩
  · intro i h
    by_contra e
    simp [flips,u,e] at h
  · unfold flips
    rw [union_comm]
    exact flips_twice x u

def somewhere (J : Finset V) (p : Finset V → Prop) (x : Finset V) :=
  ∃ y, p (paste J y x)

variable [Fintype V]

theorem face_union (J : Finset V) (p : Finset V → Prop) :
    (uniform V).E (fun x => ind (somewhere J p x)) ≤
      2^J.card * (uniform V).E (fun x => ind (p x)) := by
  have h (x : Finset V) : ind (somewhere J p x) ≤
      ∑ w ∈ J.powerset, ind (p (flips w x)) := by
    have nn (w : Finset V) (_ : w ∈ J.powerset) := ind_nn (p (flips w x))
    by_cases e : somewhere J p x
    · rw [ind,if_pos e]
      obtain ⟨y,hy⟩ := e
      obtain ⟨w,hw,eq⟩ := flips_paste J x y
      exact (show (1 : ℝ) = ind (p (flips w x)) by simp [eq,ind,hy]).trans_le
        (single_le_sum nn hw)
    · rw [ind,if_neg e]
      exact sum_nonneg nn
  refine ((uniform V).mono h).trans_eq ?_
  rw [mean_sum J.powerset (fun w x => ind (p (flips w x)))]
  have e (w : Finset V) : (uniform V).E (fun x => ind (p (flips w x))) =
      (uniform V).E (fun x => ind (p x)) :=
    mean_equiv (Function.Involutive.toPerm _ (flips_twice w)) (fun x => ind (p x))
  simp only [e,sum_const,card_powerset,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

#print axioms flips_paste
#print axioms face_union
end Bounds86
