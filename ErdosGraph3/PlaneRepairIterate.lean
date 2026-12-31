import ErdosGraph3.PlaneRepairExtend

/-!
# Covering a prescribed subfamily

Start with no representatives and choose one point per
requested block. Iterating the potential estimate bounds
the largest charge as well as the total potential.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {r x y z : ℝ}

variable [Fintype L]

theorem Family.representatives (h : Family A n) (U : Finset L) (r : ℝ) :
    ∃ S : Finset P, ∃ f : L → ℕ, Covers A U S f ∧
      total r f ≤ exp (U.card*(exp r/n)) * (n:ℝ)^2 := by
  induction U using Finset.induction_on with
  | empty =>
    refine ⟨∅,fun _ => 0,by simp [Covers,hits],?_⟩
    simp only [total,weight,card_empty,Nat.cast_zero,mul_zero,exp_zero,sum_const,
      card_univ,nsmul_eq_mul,mul_one,zero_mul,one_mul]
    exact_mod_cast h.count
  | @insert i U e ih =>
    obtain ⟨S,f,w,g⟩ := ih
    obtain ⟨p,a,b⟩ := h.pick r i f
    refine ⟨_,_,w.extend e a,b.trans ?_⟩
    rw [card_insert_of_notMem e,Nat.cast_succ,add_mul,one_mul,add_comm,exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left g (exp_pos _).le

omit [Fintype L] in
lemma charge {f : L → ℕ} (h : Covers A U S f) (i : L) :
    hits A S i ≤ f i + 1 :=
  (h.2 i).trans (Nat.add_le_add_left (by split <;> decide) _)

lemma charged_bound {f : L → ℕ} (h : total r f ≤ exp (x*(exp r/n)) * (n:ℝ)^2)
    (p : 0 < n) (i : L) :
    r*(f i:ℝ) ≤ x*(exp r/n) + 2*log n := by
  have t : weight r (f i) ≤ total r f :=
    single_le_sum (f := fun j => weight r (f j)) (fun _ _ => (weight_pos _ _).le)
      (mem_univ i)
  apply exp_le_exp.mp
  rw [exp_add,two_mul,exp_add,exp_log (by positivity),←sq]
  exact t.trans h
#print axioms Family.representatives
#print axioms charged_bound
end Bounds1159
