import ErdosGraph3.CubeSpin
import ErdosGraph3.CubeBlocks

/-!
# Choosing the unobstructed side of each lower endpoint

Use the left side unless a pair of left edges can occur on the
orbit. For bits already present, all the predecessors are on one
orbit. Thus only two choices matter at a given word. The resulting
weight differs from the common side size by at most half the
absolute spin difference.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V}

def vote (p : Finset V → Prop) (a : V) (x : Finset V) : ℝ := ind (p (x.erase a))

theorem vote_common {p : Finset V → Prop} {B : Finset V}
    (h : ∀ u v, Orbit B u v → (p u ↔ p v)) (x : Finset V) :
    ∃ q : Prop, ∀ a ∈ B, a ∈ x → (p (x.erase a) ↔ q) := by
  by_cases e : ∃ b ∈ B, b ∈ x
  · obtain ⟨b,hb,u⟩ := e
    exact ⟨p (x.erase b),fun a ha t => h _ _ (Orbit.erase_pair ha hb t u)⟩
  · exact ⟨False,fun a ha t => (e ⟨a,ha,t⟩).elim⟩

theorem vote_identity {p : Finset V → Prop} {B x : Finset V} {q : Prop}
    (h : ∀ a ∈ B, a ∈ x → (p (x.erase a) ↔ q)) :
    2 * (∑ a ∈ B, vote p a x) = (B.card : ℝ) * (ind (p x) + ind q) +
      (ind q - ind (p x)) * totalSpin B x := by
  have t (a : V) (ha : a ∈ B) :
      2 * vote p a x = ind (p x) + ind q + (ind q - ind (p x)) * spin a x := by
    by_cases hax : a ∈ x
    · rw [vote,propext (h a ha hax),spin,if_pos hax]
      ring
    · rw [vote,erase_eq_of_notMem hax,spin,if_neg hax]
      ring
  rw [mul_sum,sum_congr rfl t,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,totalSpin]

namespace Block
variable (A : Block I)

def prefer (f : Rules V) (x : Finset V) := ¬A.Hit f A.lo x

def weight (f : Rules V) (x : Finset V) :=
  (∑ a ∈ A.lo, vote (A.prefer f) a x) + ∑ a ∈ A.hi, (1 - vote (A.prefer f) a x)

theorem weight_exact {s : ℕ} (hl : A.lo.card = s) (hr : A.hi.card = s)
    (f : Rules V) (x : Finset V) :
    ∃ q : Prop, 2 * (A.weight f x - s) =
      (ind q - ind (A.prefer f x)) * (totalSpin A.lo x - totalSpin A.hi x) := by
  obtain ⟨q,h⟩ := vote_common (p := A.prefer f) (B := A.axes)
    (fun _ _ e => not_congr (A.hit_orbit e)) x
  have l := vote_identity (B := A.lo) (fun a ha => h a (mem_union_left _ ha))
  have r := vote_identity (B := A.hi) (fun a ha => h a (mem_union_right _ ha))
  rw [hl] at l
  rw [hr] at r
  refine ⟨q,?_⟩
  rw [weight,sum_sub_distrib,sum_const,nsmul_eq_mul,hr]
  linear_combination l - r

theorem weight_bound {s : ℕ} (hl : A.lo.card = s) (hr : A.hi.card = s)
    (f : Rules V) (x : Finset V) :
    |2 * (A.weight f x - s)| ≤ variation A.lo A.hi x := by
  obtain ⟨q,h⟩ := A.weight_exact hl hr f x
  rw [h,abs_mul,variation]
  apply mul_le_of_le_one_left (abs_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith [ind_nn q,ind_le q,ind_nn (A.prefer f x),ind_le (A.prefer f x)]

end Block

#print axioms vote_identity
#print axioms Block.weight_bound
end Bounds86
