import ErdosGraph3.EarlyRamseyInitial

/-!
# A weighted early stopping theorem for diagonal triples

An unconditional alternative to refining all the way down to
pairs. In a colouring with no blue n-set, q labels covering a
positive fraction of pairs under every allowed change of law
force nonnegligible red a-clique mass for some label. The two
logarithmic budgets need only be cubic in 8+q+a+q*choose(a+n,a).
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {a k m n p q i j : ℕ} {b d r h u v w y z : ℝ}

def limit (q a n : ℕ) := (price q a (length q a n))^3

lemma below (q a m : ℕ) :
    price q a m * (m+1:ℝ) * m + q < price q a m ^ 3 := by
  let b := price q a m
  have l := price_pos q a m
  have j : (m+1:ℝ) ≤ b := by unfold b price; linarith only [Nat.cast_nonneg (α := ℝ) q,Nat.cast_nonneg (α := ℝ) a]
  have x : (q:ℝ) < b := by unfold b price; linarith only [Nat.cast_nonneg (α := ℝ) m,Nat.cast_nonneg (α := ℝ) a]
  have h : (m+1:ℝ)*(m+1) ≤ b*b := mul_le_mul j j (by positivity) l.le
  have v : b ≤ b*(m+1) := le_mul_of_one_le_right l.le (by simp)
  change b * _ * _ + _ < b ^ 3
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ b from l.le),x,v]

lemma limit_ge (q a n : ℕ) :
    price q a (length q a n) * length q a n ≤ limit q a n := by
  have b := price_pos q a (length q a n)
  unfold limit
  linarith only [below q a (length q a n),
    show 0 ≤ price q a (length q a n)*(length q a n:ℝ)^2 by positivity,
    Nat.cast_nonneg (α := ℝ) q]

lemma no_payment (h : (price q a m)^3 ≤ d) :
    payment (price q a m) m m * (q * exp (-d)) < 1 := by
  have i : (q:ℝ) ≤ exp q := by linarith only [add_one_le_exp q]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right i (exp_pos (-d)).le) (show 0 ≤ payment (price q a m) m m by
      unfold payment; positivity))
  rw [payment,←exp_add,←exp_add,exp_lt_one_iff]
  linarith only [below q a m,h]

variable {V : Type} [Fintype V] {μ ν : Law V} {S T U A B Z : Finset V}
  {Γ : Finset (SimpleGraph V)} {x y z : V} {c : Finset V → Bool}
  {a k m n p q i j : ℕ} {b d r h u v : ℝ}

variable {L : ℝ} {F : Family V L} {E : SimpleGraph V}

variable [LinearOrder V]

theorem abundant (f : Step.Avoid c 3 n false) (w : Rich μ Γ r)
    (v : 0 < q) (g : #Γ ≤ q) (l : limit q a n ≤ r) (j : limit q a n ≤ d) :
    q * exp (-d) < risk μ (forbidden Γ c a) ∅ := by
  let 𝓑 := forbidden Γ c a
  have y : ∀ Z ∈ 𝓑, #Z ≤ a := fun Z i => (forbidden_iff.mp i).1.le
  obtain ⟨S,T,e,i,k,s,u⟩ :=
    selection w g c y ((limit_ge q a n).trans l) le_rfl
  obtain ⟨E,h,Z,t,m,z⟩ := finish i (inhabited ((exp_pos _).trans_le s)) k f v g e.ge
  have x : Z ∈ 𝓑 := forbidden_iff.mpr ⟨m,E,h,z⟩
  by_contra! b
  have o := mul_le_mul_of_nonneg_left b
    (show 0 ≤ payment (price q a (length q a n)) (length q a n) (length q a n) by
      unfold payment; positivity)
  exact (no_payment j).not_ge (((charged x t).trans u).trans o)

theorem stop (f : Step.Avoid c 3 n false) (w : Rich μ Γ r)
    (v : 0 < q) (g : #Γ ≤ q) (l : limit q (2^i) n ≤ r) (j : limit q (2^i) n ≤ d)
    (x : 0 ≤ r) (y : 1 ≤ d) (z : ∀ E ∈ Γ, Rare F c μ r d i E) : False :=
  (abundant f w v g l j).not_ge (initial g x y z)

#print axioms no_payment
#print axioms abundant
#print axioms stop
end Bounds562.Early
