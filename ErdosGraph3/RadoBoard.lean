import ErdosGraph3.Cyclic
import ErdosGraph3.RadoCoupling

/-!
# A finite table of degree deficits

Rows are indexed by upper bounds on the independence number.
For row k+1 the surviving vertices have independence number at most
k. In the sum of private cuts we can therefore use the degree upper
bound 2k inside the surviving set. This saves two units per vertex
of the zero-neighbour set.
-/

noncomputable section
namespace Bounds112
open Finset
open scoped Classical

variable {V : Type} {G : V → V → Prop} {s A R : Finset V} {k r : ℕ}

theorem Limited.inner_coupling (h : Limited G (k+1) s) (m : Limited G k R)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R)
    (er : r = k+1- #A) :
    2*(#A+1) * #(silent G R A) + 2*(r+2)* #{y ∈ R | degree G y A = 1} ≤
      deficit G r (silent G R A) + 4* #A*(r+1)*(r+3) := by
  have t := sum_le_sum (s := A) fun a ha => h.private_cut sub ia rs dis ha er
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_id,← mul_sum,← card_biUnion (private_disjoint G R A),← private_all] at t
  have z := h.silent_limit sub ia rs dis
  rw [← er] at z
  have size : r + #A = k+1 := er ▸ Nat.sub_add_cancel (h.cap A sub ia)
  have p := congrArg (fun i => i * #(silent G R A)) size
  linarith only [p,z.deficit_sum,t,m.private_edges (Subset.refl R) A]

theorem single_count (G : V → V → Prop) (R A : Finset V) :
    #R ≤ edges G R A + #(silent G R A) := by
  have q : ∀ y ∈ R, 1 ≤ degree G y A + (if degree G y A = 0 then 1 else 0) := by
    intro y _
    split <;> omega
  have t := sum_le_sum q
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,sum_add_distrib,sum_boole,
    edges,silent] using t

namespace Finite

structure Board where
  width : ℕ → ℕ
  bound : ℕ → ℕ → ℕ
  price : ℕ → ℕ → ℕ
  weight : ℕ → ℕ → ℕ

def Row (D : Board) (i : ℕ) : Prop :=
  ∀ {V : Type} (G : V → V → Prop) (s : Finset V), Limited G i s →
    #s ≤ D.width i ∧ deficit G i s ≤ D.bound i #s

def Earlier (D : Board) (k : ℕ) := ∀ i ≤ k, Row D i

def sideMax (D : Board) (k r z : ℕ) :=
  let a := k+1-r
  2*z + min (a*(2*(r+1)))
    ((D.bound r z + 4*a*(r+1)*(r+3) - 2*(a+1)*z) / (2*(r+2)))

def prices (D : Board) (k : ℕ) : Bool :=
  allLess (k+1) fun r => allLess (D.width r + 1) fun z =>
    decide (sideMax D k r z ≤ D.price (k+1) r)

variable {D : Board}

theorem price_sound (prev : Earlier D k) (ok : prices D k = true)
    (h : Limited G (k+1) s) (m : Limited G k R)
    (sub : A ⊆ s) (ia : Independent G A) (rs : R ⊆ s) (dis : Disjoint A R)
    (er : r = k+1- #A) (small : r ≤ k) :
    2* #R ≤ edges G R A + D.price (k+1) r := by
  have z := h.silent_limit sub ia rs dis
  rw [← er] at z
  obtain ⟨card,defi⟩ := prev r small _ _ z
  have a := of_decide_eq_true (less_sound (less_sound ok (Nat.lt_succ_of_le small))
    (Nat.lt_succ_of_le card))
  have cp := h.cap _ sub ia
  have e : k+1-r = #A := by omega
  dsimp only [sideMax] at a
  rw [e] at a
  apply le_trans (count_low_degrees G R A)
  rw [add_assoc]
  refine Nat.add_le_add_left (le_trans (Nat.add_le_add_left (le_min ?_ ?_) _) a) _
  · rw [er]
    exact h.only_one sub ia rs dis
  · have b := h.inner_coupling m sub ia rs dis er
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [mul_comm]
    omega

end Finite
end Bounds112
