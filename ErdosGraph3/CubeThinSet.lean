import ErdosGraph3.CubeAveraging

/-!
# A weighted independence bound for exceptional pairs

The directed weights are nonnegative, with arbitrary diagonal.
We find a set on which the sum of the two weights of each
distinct pair is at most one. The proof removes the closed
neighborhood of a minimum weighted degree vertex.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace ThinSet
variable {V : Type*} {I J : Finset V} {w : V → V → ℝ}

def cost (w : V → V → ℝ) (I : Finset V) (i : V) :=
  1 + ∑ j ∈ I, (w i j + w j i)

def mass (w : V → V → ℝ) (I : Finset V) := ∑ i ∈ I, cost w I i

def Light (w : V → V → ℝ) (J : Finset V) :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → w i j + w j i ≤ 1

theorem mass_eq (w : V → V → ℝ) (I : Finset V) :
    mass w I = I.card + 2*pairs w I := by
  simp only [mass,cost,pairs,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_comm (f := fun i j => w j i)]
  ring

theorem nn (h : ∀ i j, 0 ≤ w i j) (I : Finset V) : 0 ≤ mass w I :=
  sum_nonneg fun _ _ => add_nonneg zero_le_one
    (sum_nonneg fun _ _ => add_nonneg (h _ _) (h _ _))

theorem cost_mono (h : ∀ i j, 0 ≤ w i j) (s : J ⊆ I) (i : V) : cost w J i ≤ cost w I i :=
  add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => add_nonneg (h _ _) (h _ _))

theorem mass_mono (h : ∀ i j, 0 ≤ w i j) (s : J ⊆ I) {d : ℝ}
    (u : ∀ i ∈ I, d ≤ cost w I i) :
    mass w J + ((I \ J).card : ℝ)*d ≤ mass w I := by
  have a := sum_le_sum (s := J) (fun i _ => cost_mono h s i)
  have b := sum_le_sum (s := I \ J) (fun i hi => u i (mem_sdiff.mp hi).1)
  rw [sum_const,nsmul_eq_mul] at b
  exact (add_le_add a b).trans_eq ((add_comm _ _).trans (sum_sdiff s))

theorem smaller (h : ∀ i j, 0 ≤ w i j) (p : I.Nonempty) :
    ∃ i ∈ I, ∃ J ⊂ I, i ∉ J ∧ (∀ j ∈ J, w i j + w j i ≤ 1) ∧
      mass w J + ((I.card : ℝ)-J.card)^2 ≤ mass w I := by
  obtain ⟨i,hi,m⟩ := exists_min_image I (cost w I) p
  let J := I.filter fun j => j ≠ i ∧ w i j + w j i ≤ 1
  have s : J ⊆ I := filter_subset _ _
  have u : i ∉ J := by simp [J]
  refine ⟨i,hi,J,⟨s,fun t => u (t hi)⟩,u,fun j hj => (mem_filter.mp hj).2.2,?_⟩
  have r : ((I \ J).card : ℝ) ≤ cost w I i := by
    have b (j : V) (a : j ∈ I \ J) :
        (1 : ℝ) ≤ (if i = j then 1 else 0) + (w i j + w j i) := by
      by_cases e : i = j
      · rw [if_pos e]
        exact le_add_of_nonneg_right (add_nonneg (h _ _) (h _ _))
      · rw [if_neg e,zero_add]
        exact le_of_not_ge (fun v => (mem_sdiff.mp a).2
          (mem_filter.mpr ⟨(mem_sdiff.mp a).1,Ne.symm e,v⟩))
    have a := (sum_le_sum b).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun j _ _ => add_nonneg (by split <;> norm_num) (add_nonneg (h i j) (h j i))))
    simpa [cost,sum_add_distrib,hi] using a
  have e : ((I \ J).card : ℝ) = I.card - (J.card : ℝ) := by
    rw [card_sdiff_of_subset s,Nat.cast_sub (card_le_card s)]
  rw [← e,sq]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left r (by positivity))).trans
    (mass_mono h s m)

theorem combine {x y a b m : ℝ} (p : 0 ≤ a) (q : 0 ≤ b)
    (u : x^2 ≤ a*b) (v : b+y^2 ≤ m) : (x+y)^2 ≤ (a+1)*m := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ a+1))
  rcases p.eq_or_lt with h|h
  · rw [← h] at u ⊢
    rw [show x = 0 by nlinarith]
    linarith
  apply (mul_le_mul_iff_right₀ h).mp
  linarith only [sq_nonneg (a*y-x),mul_le_mul_of_nonneg_left u
    (by positivity : 0 ≤ a+1)]

theorem extract (h : ∀ i j, 0 ≤ w i j) (I : Finset V) :
    ∃ J ⊆ I, Light w J ∧ (I.card : ℝ)^2 ≤ J.card * mass w I := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with e|p
    · exact ⟨∅,empty_subset _,by simp [Light,e]⟩
    obtain ⟨i,hi,J,u,n,c,d⟩ := smaller h p
    obtain ⟨T,t,r,b⟩ := ih J u
    refine ⟨insert i T,insert_subset hi (t.trans u.1),?_,?_⟩
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|a <;> rcases mem_insert.mp hy with rfl|v
      · contradiction
      · exact c _ (t v)
      · rw [add_comm]
        exact c _ (t a)
      · exact r _ a _ v ne
    · have z := combine (Nat.cast_nonneg _) (nn h J) b d
      rw [card_insert_of_notMem (fun g => n (t g)),Nat.cast_add,Nat.cast_one]
      linarith only [z]

theorem many {k : ℕ} (h : ∀ i j, 0 ≤ w i j)
    (r : ∀ J ⊆ I, Light w J → J.card ≤ k) (l : 2*k ≤ I.card) :
    (I.card : ℝ)^2 ≤ 4*k*pairs w I := by
  obtain ⟨J,u,a,t⟩ := extract h I
  have v := t.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (r J u a)) (nn h I))
  rw [mass_eq] at v
  linarith only [v,mul_le_mul_of_nonneg_right (show 2*(k : ℝ) ≤ I.card by exact_mod_cast l)
    (Nat.cast_nonneg (α := ℝ) I.card)]

end ThinSet

#print axioms ThinSet.extract
#print axioms ThinSet.many

#print axioms ThinSet.mass_eq
#print axioms ThinSet.smaller
end Bounds86
