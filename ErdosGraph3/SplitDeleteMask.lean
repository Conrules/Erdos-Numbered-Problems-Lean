import ErdosGraph3.StarCopiesExtension

/-!
# Masks seen by a single pair or triple

For the one-sided tests in Section 2 of Alweiss, Hexagon
2612.02598v2, a local mask is a product of bounded factors supported
on small subsets of a fixed scope. A global mask is admissible if it
becomes local after all coordinates outside that scope are fixed.
-/

noncomputable section
namespace Bounds562.Star.Delete
open Finset SimpleGraph Real
open scoped Classical

open Split

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

def On (a : Finset I) (f : (I → X) → ℝ) :=
  ∀ x y, (∀ i ∈ a, x i = y i) → f x = f y

def Bound (f : (I → X) → ℝ) (A : ℝ) :=
  0 ≤ A ∧ ∀ x, 0 ≤ f x ∧ f x ≤ A

omit [DecidableEq I] in
theorem Bound.mul (u : Bound f A) (v : Bound g B) : Bound (fun x => f x * g x) (A*B) :=
  ⟨mul_nonneg u.1 v.1,fun x => ⟨mul_nonneg (u.2 x).1 (v.2 x).1,
    mul_le_mul (u.2 x).2 (v.2 x).2 (v.2 x).1 u.1⟩⟩

inductive Local (e : Finset I) (k : ℕ) : ((I → X) → ℝ) → ℝ → Prop
  | atom {a : Finset I} {f : (I → X) → ℝ} {A : ℝ}
      (sub : a ⊆ e) (sz : a.card ≤ k) (onA : On a f) (cap : Bound f A) : Local e k f A
  | mul {f g : (I → X) → ℝ} {A B : ℝ}
      (u : Local e k f A) (v : Local e k g B) : Local e k (fun x => f x * g x) (A*B)

def Seen (e : Finset I) (k : ℕ) (f : (I → X) → ℝ) (A : ℝ) :=
  ∀ x, Local e k (fun y => f (Graph.refresh e x y)) A

omit [DecidableEq I] in
theorem Local.bound (t : Local e k f A) : Bound f A := by
  induction t with
  | atom _ _ _ u => exact u
  | mul _ _ ih jh => exact ih.mul jh

theorem On.seen (u : On a f) (v : Bound f A) (s : (a ∩ e).card ≤ k) :
    Seen e k f A := by
  intro x
  refine Local.atom inter_subset_right s ?_ ⟨v.1,fun _ => v.2 _⟩
  intro y z d
  apply u
  intro i hi
  by_cases l : i ∈ e
  · simp [Graph.refresh,l,d i (mem_inter.mpr ⟨hi,l⟩)]
  simp [Graph.refresh,l]

theorem Seen.one (e : Finset I) (k : ℕ) : Seen e k (fun _ : I → X => (1:ℝ)) 1 := by
  exact On.seen (a := ∅) (fun _ _ _ => rfl) ⟨zero_le_one,fun _ => ⟨zero_le_one,le_rfl⟩⟩
    (by simp)

theorem Seen.mul (u : Seen e k f A) (v : Seen e k g B) :
    Seen e k (fun x => f x * g x) (A*B) :=
  fun x => (u x).mul (v x)

theorem Seen.bound (t : Seen e k f A) [Nonempty (I → X)] : Bound f A := by
  have j (x : I → X) : Graph.refresh e x x = x := by funext i; simp [Graph.refresh]
  exact ⟨(t (Classical.arbitrary _)).bound.1,
    fun x => by simpa only [j] using (t x).bound.2 x⟩

theorem On.fixed (t : On e K) (x y : I → X) : K (Graph.refresh e x y) = K y :=
  t _ _ (by intro i hi; simp [Graph.refresh,hi])

#print axioms On.seen
#print axioms Seen.mul
#print axioms On.fixed
end Bounds562.Star.Delete
