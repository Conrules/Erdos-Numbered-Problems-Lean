import ErdosGraph3.SplitDeleteMask

/-!
# Separation of a product of masks on one pair

For a two-coordinate scope, any product of singleton masks splits
into one function of each argument. The product of the original
caps can be kept as a scalar factor even for zero caps.
-/

noncomputable section
namespace Bounds562.Star.Delete
open Finset SimpleGraph Real
open scoped Classical

open Split

variable {I X : Type} [DecidableEq I]
  {e a b E : Finset I} {k n : ℕ} {f g h K F : (I → X) → ℝ}
  {A B C p q r H L D δ η ε : ℝ}

def UnitMask (u : X → ℝ) := ∀ x, 0 ≤ u x ∧ u x ≤ 1

theorem UnitMask.mul {u v : X → ℝ} (a : UnitMask u) (b : UnitMask v) :
    UnitMask (fun x => u x*v x) :=
  fun x => ⟨mul_nonneg (a x).1 (b x).1,mul_le_one₀ (a x).2 (b x).1 (b x).2⟩

omit [DecidableEq I] in
theorem atom_split {i : I} (s : On a f) (v : Bound f A) (q : ∀ l ∈ a, l = i) :
    ∃ u : X → ℝ, UnitMask u ∧ ∀ x, f x = A*u (x i) := by
  by_cases h : 0 < A
  · refine ⟨fun z => f (fun _ => z)/A,?_,?_⟩
    · exact fun x => ⟨div_nonneg (v.2 _).1 h.le,
        (div_le_iff₀ h).mpr (by simpa using (v.2 (fun _ => x)).2)⟩
    intro x
    rw [mul_div_cancel₀ _ h.ne']
    exact s _ _ (fun j hj => congrArg x (q j hj))
  have g := le_antisymm (le_of_not_gt h) v.1
  exact ⟨fun _ => 1,fun _ => ⟨zero_le_one,le_rfl⟩,fun x => by
    rw [mul_one]; exact (v.2 x).2.antisymm (g.trans_le (v.2 x).1)⟩

theorem Local.separate {i j : I} (t : Local {i,j} 1 f A) :
    ∃ u v : X → ℝ, UnitMask u ∧ UnitMask v ∧ ∀ x, f x = A*(u (x i)*v (x j)) := by
  induction t with
  | @atom a f A m n s b =>
    by_cases h : i ∈ a
    · obtain ⟨u,p,q⟩ := atom_split s b (i := i)
        (fun l g => card_le_one.mp n l g i h)
      exact ⟨u,fun _ => 1,p,fun _ => ⟨zero_le_one,le_rfl⟩,
        fun x => by simpa using q x⟩
    have y (l : I) (g : l ∈ a) : l = j :=
      mem_singleton.mp ((mem_insert.mp (m g)).resolve_left fun k => h (k ▸ g))
    obtain ⟨v,p,q⟩ := atom_split s b y
    exact ⟨fun _ => 1,v,fun _ => ⟨zero_le_one,le_rfl⟩,p,
      fun x => by simpa using q x⟩
  | mul _ _ ih jh =>
    obtain ⟨u,v,p,q,h⟩ := ih
    obtain ⟨w,z,r,s,l⟩ := jh
    exact ⟨_,_,p.mul r,q.mul s,fun x => by simp only [h,l]; ring⟩

#print axioms Local.separate
end Bounds562.Star.Delete
