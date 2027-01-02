import ErdosGraph3.StarCubicPossible

/-!
# Checking all pairs of directed degrees

There are only a hundred ordered pairs of positive counts to
test for each source order. The balance equation determines
the other order. All checks use the kernel.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

namespace Lift

variable {s t r u : ℕ}

abbrev All (s : ℕ) (P : ℕ → ℕ → ℕ → Prop) :=
  ∀ a : Fin 10, ∀ b : Fin 10,
  let r := a.val + 1
  let u := b.val + 1
  let t := s*r/u
  s*r = t*u → 4 ≤ t → t ≤ 64 → t%2 = 0 →
    8*r*u + 2*(s+t) ≤ 128 + s*r → P t r u

theorem Test.run (v : Test s t r u) (P : ℕ → ℕ → ℕ → Prop)
    (l : All s P) : P t r u := by
  obtain ⟨a,b,c,d,e,f,g,q,w⟩ := v
  have z := l ⟨r-1,by omega⟩ ⟨u-1,by omega⟩
  dsimp only at z
  have eq : s*r/u = t := by rw [q,Nat.mul_div_cancel _ f]
  rw [Nat.sub_add_cancel d,Nat.sub_add_cancel f,eq] at z
  exact z q a b (Nat.even_iff.mp c) w

lemma Test.fifty (v : Test 50 t r u) :
    (t = 10 ∧ r = 1 ∧ u = 5) ∨
    (t = 20 ∧ r = 2 ∧ u = 5) ∨
    (t = 50 ∧ r = 3 ∧ u = 3) ∨
    (t = 50 ∧ r = 4 ∧ u = 4) :=
  v.run (fun t r u =>
    (t = 10 ∧ r = 1 ∧ u = 5) ∨
    (t = 20 ∧ r = 2 ∧ u = 5) ∨
    (t = 50 ∧ r = 3 ∧ u = 3) ∨
    (t = 50 ∧ r = 4 ∧ u = 4)) (by decide +kernel)

lemma Test.ten (v : Test 10 t r u) : r*u + 4 ≤ 10 + r → 5 ∣ t :=
  v.run (fun t r u => r*u + 4 ≤ 10 + r → 5 ∣ t) (by decide +kernel)

lemma Test.fifty_four (v : Test 54 t r u) : r*u = 3*r ∨ r*u = 3*r + 4 :=
  v.run (fun _ r u => r*u = 3*r ∨ r*u = 3*r + 4) (by decide +kernel)

end Lift

#print axioms Lift.Test.run
#print axioms Lift.Test.fifty
#print axioms Lift.Test.fifty_four
end Bounds552.Cubic
