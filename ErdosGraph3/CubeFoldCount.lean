import ErdosGraph3.CubeFoldRatio

/-!
# Returning an effective calculation to ordinary cube edges

A check on any reversible distribution of states suffices.
After passage to unit weights, the average local field gives
the edge count and the signed rule has odd squares.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Fold

open Bounds86.Weights Bounds86.Signing

variable {w v : List ℕ} {m n p q : ℕ}

variable {α : Type} {A : Action α} {C : Word → Bool}

open Bounds86.Chroma Bounds86.Shape

variable {a b d : ℕ} {f : Word → ℤ}

def field (A : Action α) (F : α → ℤ) (i : α) := F i * A F i

theorem count (n : ℕ) (p : ∀ x, IsSign (f x)) :
    (4:ℝ)*((realize (Signing.blind n f)).edgeSet.ncard : ℝ) =
      2^n*n + ∑ x : Finset (Fin n),
        ((f (tailZero x) * op (List.replicate n 1) f (tailZero x) : ℤ) : ℝ) := by
  have e := Chroma.magnitude (realize_sub (Signing.blind n f))
  rw [realize_rule] at e
  have z := scale_mean (height (rule n f))
  rw [mean_height] at z
  simp only [height,rule_sign p,← Int.cast_sum,spin_sum] at z
  rw [Int.cast_sum] at z
  linarith only [e,z]

theorem integer_count (p : ∀ x, IsSign (f x)) (n : ℕ) :
    (4:ℤ)*((realize (Signing.blind n f)).edgeSet.ncard : ℤ) =
      2^n*n + ∑ x : Finset (Fin n), f (tailZero x) * op (List.replicate n 1) f (tailZero x) := by
  exact_mod_cast count n p

def Total (n a b d : ℕ) (A : Action α) (F : α → ℤ) :=
  ∀ c : Finset (Fin n) → α, Reversible c A →
    (b:ℤ) * (∑ x, field A F (c x)) + 2^n*d = 2^n*a

theorem Covers.graph (h : Covers (List.replicate n 1) A) {F : α → ℤ}
    (p : ∀ i, IsSign (F i)) (t : Total n a b d A F) :
    ∃ H : Graph n, H ≤ cube n ∧ OddFaces (edgeRule H) ∧ mono H = 0 ∧
      4*b*H.edgeSet.ncard + 2^n*d = 2^n*(b*n+a) := by
  obtain ⟨s,c,v,z⟩ := h
  let f := copy s c F
  have u (x) : IsSign (f x) := (v x).mul (p _)
  have g (x) : f x * op (List.replicate n 1) f x = field A F (c x) := by
    unfold f
    rw [z,copy,mul_mul_mul_comm,(v x).self,one_mul,field]
  have q := integer_count u n
  simp only [g] at q
  have r := t _ (symmetry v z)
  refine ⟨realize (Signing.blind n f),realize_sub _,?_,?_,?_⟩
  · rw [realize_rule]
    exact odd_faces u n
  · have j := total_count (realize (Signing.blind n f))
    rw [realize_rule,(odd_faces u n).total (Signing.blind n f),sub_self,mul_zero] at j
    exact_mod_cast (show (mono (realize (Signing.blind n f)) : ℝ) = 0 by linarith only [j])
  have y : (4:ℤ)*b*((realize (Signing.blind n f)).edgeSet.ncard : ℤ) + 2^n*d =
      2^n*((b:ℤ)*n+a) := by
    linarith only [congrArg (fun k => (b:ℤ)*k) q,r]
  exact_mod_cast y

end Fold

#print axioms Fold.count
#print axioms Fold.integer_count
#print axioms Fold.Covers.graph
end Bounds86
