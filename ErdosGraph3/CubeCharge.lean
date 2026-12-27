import ErdosGraph3.CubeVote
import ErdosGraph3.CubeScore

/-!
# Charging selected edges to an obstruction

Each test is applied at the lower endpoint. When the left side
is chosen, no left edge contributes positive net bias. When the
right side is chosen, positive net bias requires hits on both
sides. We therefore charge only one of the two sides.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {I : Finset V}

theorem selected (f : Rules V) {i a : V} (hne : a ≠ i)
    (p b : Finset V → Prop)
    (r : ∀ x : Finset V, a ∉ x → p x → i ∉ x → f i x = 1 → f i (insert a x) = 1 → b x) :
    (uniform V).E (fun x => vote p a x * lower f i x) ≤
      2 * (uniform V).E (fun x => ind (b x)) := by
  let t (x : Finset V) := vote p a x * lower f i x
  have e (x : Finset V) :
      t x + t (toggle a x) ≤ 2 * ind (b (x.erase a)) := by
    dsimp only [t,vote]
    rw [toggle_erase,← mul_add]
    by_cases c : p (x.erase a)
    · rw [ind,if_pos c,one_mul]
      exact lower_axis hne x _ (r _ (notMem_erase _ _) c)
    · rw [ind,if_neg c,zero_mul]
      exact mul_nonneg (by norm_num) (ind_nn _)
  have h := (uniform V).mono e
  rw [(uniform V).add,mean_toggle,(uniform V).left] at h
  change (uniform V).E t ≤ _
  linarith only [h,mean_erase a b]

namespace Block
variable (A : Block I) (f : Rules V)

def obstruction := (uniform V).E (fun x => ind (A.Bad f x))

theorem left_charge {a : V} (ha : a ∈ A.lo) :
    (uniform V).E (fun x => vote (A.prefer f) a x * lower f A.p x) ≤ 0 := by
  have h := selected f (A.low a ha).2.ne (A.prefer f) (fun _ => False)
    (fun x u t _ e g => t ⟨x,Orbit.refl _ _,a,ha,u,e,g⟩)
  simpa only [ind,if_false,(uniform V).const,mul_zero] using h

theorem right_charge {a : V} (ha : a ∈ A.hi) :
    (uniform V).E (fun x => (1 - vote (A.prefer f) a x) * lower f A.p x) ≤
      2 * A.obstruction f := by
  have e (x : Finset V) : 1 - vote (A.prefer f) a x = vote (A.Hit f A.lo) a x := by
    by_cases u : A.Hit f A.lo (x.erase a) <;> simp [vote,ind,prefer,u]
  simp only [e]
  exact selected f (A.high a ha).2.ne' _ (A.Bad f)
    (fun x u t v z w => ⟨v,t,x,Orbit.refl _ _,a,ha,u,z,w⟩)

theorem weight_mean :
    (uniform V).E (fun x => A.weight f x * lower f A.p x) ≤
      A.hi.card * (2 * A.obstruction f) := by
  simp only [weight,add_mul,sum_mul,(uniform V).add]
  rw [mean_sum A.lo (fun a x => vote (A.prefer f) a x * lower f A.p x),
      mean_sum A.hi (fun a x => (1 - vote (A.prefer f) a x) * lower f A.p x)]
  refine (add_le_add (sum_nonpos (fun a ha => A.left_charge f ha))
    (sum_le_sum (fun a ha => A.right_charge f ha))).trans_eq ?_
  rw [zero_add,sum_const,nsmul_eq_mul]

end Block

#print axioms selected
#print axioms Block.weight_mean
end Bounds86
