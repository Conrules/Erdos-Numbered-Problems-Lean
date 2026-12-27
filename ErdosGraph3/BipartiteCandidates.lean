import ErdosGraph3.BipartiteWeighted

/-!
# Finding the last two labels

Choose a and b with χ(2a)=χ(2b)=1. Restrict to x with
χ(x+a)χ(x+b) = −χ(a+b), discard zero and separate by χ(2x).
One of the two sets has size at least (q−5)/4. Neither a
nor b belongs to that set.
-/

noncomputable section
namespace Bounds558.Signs
open Finset
open scoped Classical

variable {I K : Type} [Fintype I] [Field K] [Fintype K] [DecidableEq K]
  {S : I → I → ℤ} {a : I → K}

local notation "χ" => quadraticChar K

theorem first_pair (odd : ringChar K ≠ 2) (large : 25 ≤ Fintype.card K) :
    ∃ a b : K, χ (a+a) = 1 ∧ χ (b+b) = 1 ∧ a ≠ b ∧ a+b ≠ 0 := by
  let A := initial K 1
  have h : 2*#A+1 = Fintype.card K := start_size odd (Or.inl rfl)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < #A by omega)
  have f : #({a,-a} : Finset K) ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨b,hb,n⟩ := Finset.not_subset.mp (show ¬ A ⊆ {a,-a} from
    fun w => (show 2 < #A by omega).not_ge ((card_le_card w).trans f))
  simp at n
  exact ⟨a,b,(mem_filter.mp ha).2,(mem_filter.mp hb).2,Ne.symm n.1,
    fun e => n.2 (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e))⟩

variable {a₀ b₀ : K}

def eligible (a b : K) := univ.filter fun x => χ (x+a)*χ (x+b) = -χ (a+b)

theorem candidate_count (odd : ringChar K ≠ 2) (d : a₀ ≠ b₀) (v : a₀+b₀ ≠ 0) :
    2*#(eligible a₀ b₀)+2 = (Fintype.card K:ℤ)+χ (a₀+b₀) := by
  have u := (signed_of_ne v).neg
  have h (x : K) (_ : x ∈ univ) :
      (2*(if χ (x+a₀)*χ (x+b₀) = -χ (a₀+b₀) then (1:ℤ) else 0) +
      (if x = -a₀ then 1 else 0)) + (if x = -b₀ then 1 else 0) =
        1+(-χ (a₀+b₀))*(χ (x+a₀)*χ (x+b₀)) := by
    have r : (if (x+a₀)*(x+b₀) = 0 then (1:ℤ) else 0) =
        (if x = -a₀ then 1 else 0) + (if x = -b₀ then 1 else 0) := by
      have q : -a₀ ≠ -b₀ := neg_injective.ne d
      simp only [mul_eq_zero,add_eq_zero_iff_eq_neg]
      split_ifs <;> first | rfl | (norm_num; grind)
    have w := signed_hit u ((x+a₀)*(x+b₀))
    rw [map_mul,r,← add_assoc] at w
    exact w
  have w := sum_congr rfl h
  have t : (∑ x, if χ (x+a₀)*χ (x+b₀) = -χ (a₀+b₀) then (1:ℤ) else 0) =
      #(eligible a₀ b₀) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rfl
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,t,sum_ite_eq',sum_ite_eq',
    if_pos (mem_univ _),if_pos (mem_univ _),sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    mul_one,← Finset.mul_sum,correlation odd d] at w
  linarith only [w]

structure Pool (a b : K) (s : ℤ) (C : Finset K) : Prop where
  ha : χ (a+a) = 1
  hb : χ (b+b) = 1
  ne : a ≠ b
  ab : Signed (χ (a+b))
  sign : Signed s
  diag : ∀ x ∈ C, χ (x+x) = s
  relation : ∀ x ∈ C, χ (x+a)*χ (x+b) = -χ (a+b)
  size : Fintype.card K ≤ 4*#C+5

theorem find_pool (odd : ringChar K ≠ 2) (large : 25 ≤ Fintype.card K) :
    ∃ (a b : K) (s : ℤ) (C : Finset K), Pool a b s C := by
  obtain ⟨a,b,ha,hb,d,v⟩ := first_pair odd large
  let D (s : ℤ) := (eligible a b).filter fun x => χ (x+x) = s
  have z : eligible a b ⊆ insert 0 (D 1 ∪ D (-1)) := by
    intro x hx
    by_cases n : x = 0
    · exact mem_insert.mpr (Or.inl n)
    have f : x+x ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (Ring.two_ne_zero odd) n
    apply mem_insert.mpr
    right
    apply mem_union.mpr
    exact (quadraticChar_dichotomy f).imp (fun e => mem_filter.mpr ⟨hx,e⟩)
      (fun e => mem_filter.mpr ⟨hx,e⟩)
  have c := card_le_card z
  have u := card_insert_le (0:K) (D 1 ∪ D (-1))
  have g := card_union_le (D 1) (D (-1))
  have r := candidate_count odd d v
  have s := signed_of_ne v
  have bnd : -1 ≤ χ (a+b) := by rcases s with s|s <;> omega
  obtain ⟨t,ht,w⟩ : ∃ t : ℤ, Signed t ∧ Fintype.card K ≤ 4*#(D t)+5 := by
    rcases le_total #(D 1) #(D (-1)) with h|h
    · exact ⟨-1,Or.inr rfl,by omega⟩
    exact ⟨1,Or.inl rfl,by omega⟩
  exact ⟨a,b,t,D t,ha,hb,d,s,ht,fun _ hx => (mem_filter.mp hx).2,
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2,w⟩

#print axioms find_pool
end Bounds558.Signs
