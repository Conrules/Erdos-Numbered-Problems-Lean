import ErdosGraph3.CubeNext

/-!
# Vote imbalance along a moving cut

Use the common decision at a left predecessor as a reference
for all predecessors. If no left bit is present, take a right
predecessor instead. Only right deletions at a split can differ
from the reference.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {f : Rules V}

def modelVote (p q : Prop) (a : V) (x : Finset V) :=
  (ind p + ind q + (ind q - ind p) * spin a x) / 2

theorem model_value (p q : Prop) (a : V) (x : Finset V) :
    modelVote p q a x = if a ∈ x then ind q else ind p := by
  by_cases h : a ∈ x <;> simp [modelVote,spin,h]
  ring

namespace Block
variable (A : Block I) (x : Finset V)

def model (p q : Prop) :=
  (∑ a ∈ A.lo, modelVote p q a x) + ∑ a ∈ A.hi, (1 - modelVote p q a x)

theorem model_sum (p q : Prop) (L : Finset V) :
    2 * (∑ a ∈ L, modelVote p q a x) =
    L.card * (ind p + ind q) + (ind q - ind p) * totalSpin L x := by
  simp only [modelVote,div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,totalSpin]
  ring

theorem model_bound {s : ℕ} (hl : A.lo.card = s) (hr : A.hi.card = s) (p q : Prop) :
    |2 * (A.model x p q - s)| ≤ variation A.lo A.hi x := by
  have l := model_sum x p q A.lo
  have r := model_sum x p q A.hi
  rw [hl] at l
  rw [hr] at r
  have e : 2 * (A.model x p q - s) =
      (ind q - ind p) * (totalSpin A.lo x - totalSpin A.hi x) := by
    rw [model,sum_sub_distrib,sum_const,nsmul_eq_mul,hr]
    linear_combination l - r
  rw [e,abs_mul,variation]
  apply mul_le_of_le_one_left (abs_nonneg _)
  apply abs_le.mpr
  constructor <;> linarith [ind_nn q,ind_le q,ind_nn p,ind_le p]

theorem common_side (h : SideSymmetric I f) (ni : A.p ∉ x) :
    ∃ q : Prop, (∀ a ∈ A.lo, a ∈ x → (Seen I f A.p (x.erase a) ↔ q)) ∧
      ∀ b ∈ A.hi, b ∈ x → ¬SplitAt I f A.p b x → (Seen I f A.p (x.erase b) ↔ q) := by
  by_cases e : ∃ a ∈ A.lo, a ∈ x
  · obtain ⟨a,ha,ax⟩ := e
    refine ⟨Seen I f A.p (x.erase a),fun b hb bx =>
      Seen.pre_iff (Orbit.erase_pair (mem_pre.mpr (A.low _ hb)) (mem_pre.mpr (A.low _ ha))
        bx ax),?_⟩
    intro b _ bx t
    exact Iff.symm (by_contra fun z => t ⟨ni,bx,a,mem_pre.mpr (A.low _ ha),ax,z⟩)
  · obtain ⟨q,t⟩ := vote_common (p := Seen I f A.p) (B := post I A.p)
      (fun _ _ g => Seen.post_iff h A.pin g) x
    exact ⟨q,fun a ha ax => (e ⟨a,ha,ax⟩).elim,fun b hb bx _ =>
      t b (mem_post.mpr (A.high _ hb)) bx⟩

theorem model_error (h : SideSymmetric I f) (ni : A.p ∉ x) :
    ∃ q : Prop, |A.tally (Seen I f A.p) x - A.model x (Seen I f A.p x) q| ≤
      ∑ b ∈ A.hi, ind (SplitAt I f A.p b x) := by
  obtain ⟨q,l,r⟩ := A.common_side x h ni
  let p := Seen I f A.p
  have u (a : V) (ha : a ∈ A.lo) : vote p a x = modelVote (p x) q a x := by
    rw [vote,model_value]
    by_cases v : a ∈ x
    · rw [if_pos v]
      exact congrArg ind (propext (l _ ha v))
    · rw [if_neg v,erase_eq_of_notMem v]
  have v (b : V) (hb : b ∈ A.hi) :
      |vote (fun y => ¬p y) b x - (1 - modelVote (p x) q b x)| ≤
        ind (SplitAt I f A.p b x) := by
    rw [vote,model_value]
    by_cases z : SplitAt I f A.p b x
    · rw [if_pos z.2.1,show ind (SplitAt I f A.p b x) = 1 from if_pos z]
      apply abs_le.mpr
      constructor <;> linarith [ind_nn q,ind_le q,ind_nn (¬p (x.erase b)),ind_le (¬p (x.erase b))]
    rw [show ind (SplitAt I f A.p b x) = 0 from if_neg z]
    by_cases bx : b ∈ x
    · have e : p (x.erase b) ↔ q := r _ hb bx z
      rw [if_pos bx,propext e]
      by_cases s : q <;> simp [ind,s]
    · rw [if_neg bx,erase_eq_of_notMem bx]
      by_cases s : p x <;> simp [ind,s]
  refine ⟨q,?_⟩
  change |A.tally p x - A.model x (p x) q| ≤ _
  rw [tally,model,sum_congr rfl u,add_sub_add_left_eq_sub,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum v)

end Block

#print axioms Block.model_bound
#print axioms Block.model_error
end Bounds86
