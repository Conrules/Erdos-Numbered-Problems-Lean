import ErdosGraph3.CubeFoldStitch

/-!
# An effective operator on a smaller cube

Each input word selects a smaller state and a sign. Multiplying
a function of that state by the sign intertwines the operators.
This property survives both the weight substitutions and the
addition of a Hamming block.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Fold

open Bounds86.Weights Bounds86.Signing

variable {w v : List ℕ} {m n p q : ℕ}

abbrev Action (α : Type) := (α → ℤ) → α → ℤ

variable {α : Type} {A : Action α} {C : Word → Bool}

def side (p : ℕ) (A : Action α) : Action (Bool × α) := fun F x =>
  if x.1 then (p:ℤ)*F (false,x.2) - A (fun y => F (true,y)) x.2
  else A (fun y => F (false,y)) x.2 + F (true,x.2)

def axis (m : ℕ) : Action Bool := fun F b => m*F (!b)

def copy (s : Word → ℤ) (c : Word → α) (F : α → ℤ) (x : Word) := s x * F (c x)

def Covers (w : List ℕ) (A : Action α) :=
  ∃ (s : Word → ℤ) (c : Word → α), (∀ x, IsSign (s x)) ∧
    ∀ F x, op w (copy s c F) x = s x * A F (c x)

theorem one (m : ℕ) : Covers [m] (axis m) := by
  refine ⟨fun _ => 1,fun x => x 0,fun _ => Or.inl rfl,fun F x => ?_⟩
  obtain ⟨b,x,rfl⟩ := decompose x
  simp [op_push,copy,axis]

theorem Covers.change (h : Covers w A) (l : Lifts w v) : Covers v A := by
  obtain ⟨s,c,t,e⟩ := h
  obtain ⟨u,g,k,r⟩ := l
  refine ⟨fun x => u x*s (g x),fun x => c (g x),fun x => (k x).mul (t _),fun F x => ?_⟩
  have a : copy (fun x => u x*s (g x)) (fun x => c (g x)) F =
      liftBy u g (copy s c F) := by
    ext i
    simp [copy,liftBy,mul_assoc]
  rw [a,r,e,mul_assoc]

theorem Covers.extend (h : Covers w A) (t : Perfect p C) :
    Covers (w ++ List.replicate p 1) (side p A) := by
  obtain ⟨s,c,b,e⟩ := h
  let z := fun x => tag w.length p C x * s (first w.length x)
  let d : Word → Bool × α := fun x => (C (after w.length x),c (first w.length x))
  refine ⟨z,d,fun x => (tag_sign t _ x).mul (b _),fun F x => ?_⟩
  let f := copy s c (fun y => F (false,y))
  let g := copy s c (fun y => F (true,y))
  have j : copy z d F = stitch w p C f g := by
    funext y
    rw [stitch_eval t]
    cases a : C (after w.length y) <;> simp [copy,z,d,f,g,a,mul_assoc]
  rw [j,stitch_op,stitch_eval t]
  unfold f g
  rw [e,e]
  cases a : C (after w.length x) <;> simp [copy,z,d,side,a] <;> ring

end Fold

#print axioms Fold.one
#print axioms Fold.Covers.change
#print axioms Fold.Covers.extend
end Bounds86
