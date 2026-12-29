import ErdosGraph3.CubeWeightsOperator

/-!
# Transporting a signed degree condition

A refinement acts by pulling back the source function and
multiplying by a sign. We verify an integer operator identity,
so no real matrix norm or approximation enters.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Weights

variable {w v z : List ℕ} {a b c d r n k t : ℕ} {P : ℤ → Prop}

def energy (w : List ℕ) := (w.map (·^2)).sum

@[simp] theorem energy_cons (a : ℕ) (w : List ℕ) :
    energy (a::w) = a^2 + energy w := rfl
@[simp] theorem energy_nil : energy [] = 0 := rfl

def Positive (w : List ℕ) := ∀ a ∈ w, 0 < a

@[simp] theorem positive_cons : Positive (a::w) ↔ 0 < a ∧ Positive w := by simp [Positive]
@[simp] theorem positive_nil : Positive [] := by simp [Positive]

def liftBy (s : Word → ℤ) (g : Word → Word) (f : Word → ℤ) (x : Word) := s x*f (g x)

def Lifts (w v : List ℕ) := ∃ (s : Word → ℤ) (g : Word → Word), (∀ x, IsSign (s x)) ∧
  ∀ (f : Word → ℤ) (x : Word), op v (liftBy s g f) x = s x * op w f (g x)

structure Refines (w v : List ℕ) : Prop where
  norm : energy v = energy w
  positive : Positive w → Positive v
  lifts : Lifts w v

theorem Lifts.field (l : Lifts w v) (h : Field w P) : Field v P := by
  obtain ⟨s,g,p,t⟩ := l
  obtain ⟨f,b,r⟩ := h
  refine ⟨liftBy s g f,fun x => (p x).mul (b _),fun x => ?_⟩
  rw [t,liftBy,mul_mul_mul_comm,(p x).self,one_mul]
  exact r _

theorem Lifts.trans (p : Lifts w v) (q : Lifts v z) : Lifts w z := by
  obtain ⟨s,g,u,t⟩ := p
  obtain ⟨e,k,j,y⟩ := q
  refine ⟨fun x => e x*s (k x), fun x => g (k x), fun x => (j x).mul (u _),fun f x => ?_⟩
  have h : liftBy (fun x => e x*s (k x)) (fun x => g (k x)) f = liftBy e k (liftBy s g f) := by
    funext i
    simp [liftBy,mul_assoc]
  rw [h,y,t,mul_assoc]

theorem Refines.trans (p : Refines w v) (q : Refines v z) : Refines w z :=
  ⟨q.norm.trans p.norm,q.positive ∘ p.positive,p.lifts.trans q.lifts⟩

theorem Refines.refl (w : List ℕ) : Refines w w := by
  refine ⟨rfl,id,fun _ => 1,id,fun _ => Or.inl rfl,fun f x => ?_⟩
  rw [show liftBy (fun _ => 1) id f = f by ext; simp [liftBy],one_mul,id_eq]

theorem Refines.cons (p : Refines w v) (a : ℕ) : Refines (a::w) (a::v) := by
  refine ⟨by simp [p.norm],?_,?_⟩
  · rw [positive_cons,positive_cons]
    exact And.imp_right p.positive
  obtain ⟨s,g,u,t⟩ := p.lifts
  refine ⟨fun x => s (rest x),fun x => push (x 0) (g (rest x)),fun x => u _,fun f x => ?_⟩
  obtain ⟨b,x,rfl⟩ := decompose x
  change op (a::v) _ (push b x) = s x * op (a::w) f (push b (g x))
  rw [op_push,op_push]
  change a*(s x*f (push (!b) (g x))) + unit b * op v (liftBy s g (fun y => f (push b y))) x = _
  rw [t]
  ring

theorem Refines.prepend (p : Refines w v) (z : List ℕ) : Refines (z++w) (z++v) := by
  induction z with
  | nil => exact p
  | cons a z ih => exact ih.cons a

end Weights

#print axioms Weights.Lifts.field
#print axioms Weights.Lifts.trans
#print axioms Weights.Refines.cons
#print axioms Weights.Refines.prepend
end Bounds86
