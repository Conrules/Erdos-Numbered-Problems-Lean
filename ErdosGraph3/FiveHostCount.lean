import ErdosGraph3.FiveCollapse
import ErdosGraph3.FiveHostAverage

/-!
# Finite lower bounds on the number of five-vertex witnesses

We count ordered 5-tuples of distinct vertices on which the
specified graph occurs in some order with distinct edge colours.
For the split host the possible losses are covered by the six
cross-slot equalities. For every other host the loss is at most n.
-/

noncomputable section
namespace Bounds811.Five
open Finset
open scoped Classical
variable {V : Type*} {m d den : ℕ} {c : V → V → C m} {k : Host}

def Host.loss (k : Host) (n : ℕ) := if k = .split then 6*n^4 else n

private def bad (k : Host) (v : Slots V) : ℤ :=
  if k = .split then (if crossEqual v then 1 else 0)
  else (if allEqual v then 1 else 0)

private def six : Slots V → ℤ
  | (x,y,z,u,v) =>
    (if x = u then 1 else 0) + (if x = v then 1 else 0) +
    (if y = u then 1 else 0) + (if y = v then 1 else 0) +
    (if z = u then 1 else 0) + (if z = v then 1 else 0)

private theorem bad_le_six (v : Slots V) : bad .split v ≤ six v := by
  rcases v with ⟨x,y,z,u,v⟩
  unfold bad
  rw [if_pos rfl]
  unfold six
  split
  · rename_i e
    unfold crossEqual at e
    grind
  · grind

variable [Fintype V]

private theorem six_sum :
    (∑ v : Slots V, six v) = 6*(Fintype.card V:ℤ)^4 := by
  have both (x : V) : (∑ u, ∑ _v : V, if x = u then (1:ℤ) else 0) =
      (Fintype.card V:ℤ) := by
    rw [sum_comm]
    simp
  simp only [Fintype.sum_prod_type,six,sum_add_distrib,both,sum_ite_eq,mem_univ,if_true,
    sum_const,nsmul_eq_mul,card_univ,mul_one]
  ring

private theorem equal_sum :
    ∑ v : Slots V, (if allEqual v then (1:ℤ) else 0) = Fintype.card V := by
  have e : ∀ x y z u v : V, (if allEqual (x,y,z,u,v) then (1:ℤ) else 0) =
      if x = v then (if x = u then (if x = z then (if x = y then 1 else 0)
        else 0) else 0) else 0 := by
    intro x y z u v
    unfold allEqual
    split_ifs <;> grind
  simp only [Fintype.sum_prod_type,e,sum_ite_eq,mem_univ,if_true,sum_const,
    card_univ,nsmul_eq_mul,mul_one]

private theorem loss_sum (k : Host) :
    (∑ v : Slots V, bad k v) ≤ k.loss (Fintype.card V) := by
  by_cases e : k = .split
  · subst k
    apply (sum_le_sum (s := univ) (fun v _ => bad_le_six v)).trans
    simp [six_sum, Host.loss]
  · simp only [bad,e,if_false,Host.loss,equal_sum]
    exact le_rfl

def Host.witnesses (k : Host) (c : V → V → C m) := univ.filter (k.Witness c)

private theorem one_slot (h : Balanced c d) (k : Host) (v : Slots V) :
    (∑ l, (model h).weight v l * k.signal l) ≤
      (m:ℤ)^10 * (bad k v + if k.Witness c v then 1 else 0) := by
  rw [← (model h).weight_sum v,sum_mul]
  refine sum_le_sum fun l _ => ?_
  by_cases p : (model h).weight v l = 0
  · simp [p]
  apply mul_le_mul_of_nonneg_left _ ((model h).weight_nonneg _ _)
  have nn : 0 ≤ bad k v := by unfold bad; split_ifs <;> decide
  by_cases s : k.signal l = 0
  · rw [s]; split <;> omega
  apply (k.signal_le l).trans
  rcases Host.classify h p s with ok|flat|⟨rfl,co⟩
  · rw [if_pos ok]
    omega
  · have b : crossEqual v := by
      rcases v with ⟨x,y,z,u,v⟩
      exact Or.inl flat.2.2.1
    unfold bad
    rw [if_pos b,if_pos flat,ite_self]
    split <;> decide
  · simp only [bad,if_true,if_pos co]
    split <;> decide

theorem Host.upper (h : Balanced c d) (k : Host) :
    (model h).total k.signal ≤
      (m:ℤ)^10 * ((k.loss (Fintype.card V) : ℤ) + #(k.witnesses c)) := by
  apply (sum_le_sum (s := univ) (fun v _ => one_slot h k v)).trans
  rw [← mul_sum,sum_add_distrib,sum_boole]
  exact mul_le_mul_of_nonneg_left (add_le_add (loss_sum _) le_rfl) (by positivity)

theorem Host.count {D : Atlas m} (ok : D.Works k den) (hm : 0 < m)
    (h : Balanced c d) :
    Fintype.card V ^ 5 ≤ den * (k.loss (Fintype.card V) + #(k.witnesses c)) := by
  have lo := (model h).weighted_host ok (by positivity)
  have hi := Host.upper h k
  have all := lo.trans (mul_le_mul_of_nonneg_left hi (by positivity))
  have e : (Fintype.card V:ℤ)^5 ≤
      (den:ℤ) * ((k.loss (Fintype.card V) : ℤ) + #(k.witnesses c)) := by
    apply le_of_mul_le_mul_left _ (show 0 < (m:ℤ)^10 by positivity)
    convert all using 1
    ring
  exact_mod_cast e

#print axioms Host.count
end Bounds811.Five
