import ErdosGraph3.BipartiteLeverage

/-!
# Ruling out rank three

If the projection has trace three, every diagonal is larger
than 1/5. The critical zero minor forces the projection rows
above every zero entry of E to be proportional. Hence there
are at most four zeros in any row, counting the diagonal.
Three such zero sets cannot cover thirteen points.
-/

noncomputable section
namespace Bounds558.Thirteen
open Matrix Finset
open scoped Classical
open Trace (Projector J)

variable {V H : Type} [Fintype V] [Fintype H] [DecidableEq V]
  {E P B : Matrix V V ℚ} {Y : Matrix H V ℚ}
  {i j k z : V}

def holes (E : Matrix V V ℚ) (i : V) := univ.filter fun j => E i j = 0

namespace Panel
variable (g : Panel B E Y)
include g

theorem transfer (h : E i j = 0) {Z : Matrix V V ℚ} (a : ∃ A, Z = E*A)
    (k z : V) : E i k * Z j z = E j k * Z i z := by
  obtain ⟨A,rfl⟩ := a
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  exact sum_congr rfl fun x _ => by rw [← mul_assoc,← mul_assoc,g.cross g.rank_le h k x,
    mul_comm (E i x) (E j k)]

theorem tight_pair (h : E i j = 0) (p : Projector E P) (u : 0 < P i i) :
    P i j ^ 2 = P i i * P j j := by
  have a : ∃ k, E i k ≠ 0 := by
    by_contra! z
    obtain ⟨A,r⟩ := p.through
    rw [r,Matrix.mul_apply] at u
    simp [z] at u
  obtain ⟨k,hk⟩ := a
  have x := g.transfer h p.through k j
  have y := g.transfer h p.through k i
  rw [show P j i = P i j from congrArg (fun A : Matrix V V ℚ => A i j) p.symmetric] at y
  apply mul_left_cancel₀ hk
  linarith only [congrArg (· * P i i) x,congrArg (· * P i j) y]

theorem few_holes (h : E.rank = 3) (i : V) : #(holes E i) ≤ 4 := by
  obtain ⟨P,p⟩ := Trace.project g.es
  have u : 0 < P i i := lt_trans (by norm_num) (g.wide h p i)
  have s : ∑ j ∈ holes E i, P i i * P j j ≤ P i i := by
    calc
      _ = ∑ j ∈ holes E i, P i j ^ 2 :=
        sum_congr rfl fun j hj => (g.tight_pair (mem_filter.mp hj).2 p u).symm
      _ ≤ ∑ j, P i j ^ 2 := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = _ := project_square p i
  rw [← Finset.mul_sum] at s
  have t : (∑ j ∈ holes E i, P j j) ≤ 1 :=
    le_of_mul_le_mul_left (s.trans_eq (mul_one _).symm) u
  have e : (holes E i).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,g.hollow i⟩⟩
  have q := (sum_lt_sum_of_nonempty e fun j _ => g.wide h p j).trans_le t
  rw [sum_const,nsmul_eq_mul] at q
  have w : (#(holes E i):ℚ) < 5 := by linarith only [q]
  exact Nat.le_of_lt_succ (by exact_mod_cast w)

theorem another (h : E.rank = 3) (i j k : V) :
    ∃ z, E i z ≠ 0 ∧ E j z ≠ 0 ∧ E k z ≠ 0 := by
  let S := (holes E i ∪ holes E j) ∪ holes E k
  have n : #S < #(@univ V _) := by
    rw [card_univ,g.low]
    have u := card_union_le (holes E i ∪ holes E j) (holes E k)
    have v := card_union_le (holes E i) (holes E j)
    have := g.few_holes h i
    have := g.few_holes h j
    have := g.few_holes h k
    unfold S
    omega
  obtain ⟨z,_,hz⟩ := Finset.not_subset.mp (show ¬ univ ⊆ S from
    fun u => n.not_ge (card_le_card u))
  simp [S,holes] at hz
  exact ⟨z,by tauto⟩

theorem rank_two : E.rank ≤ 2 := by
  by_contra! n
  have h := g.rank_le
  have r : E.rank = 3 := by omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by rw [g.low]; decide)
  obtain ⟨j,ij,_⟩ := g.another r i i i
  obtain ⟨k,ik,jk,_⟩ := g.another r i j j
  obtain ⟨z,iz,jz,kz⟩ := g.another r i j k
  refine tri_nonzero ?_ ?_ ?_ (g.four h i j k z)
  · rw [mul_pow,g.unit_sq ij,g.unit_sq kz,mul_one]
  · rw [mul_pow,g.unit_sq ik,g.unit_sq jz,mul_one]
  · rw [mul_pow,g.unit_sq iz,g.unit_sq jk,mul_one]

end Panel
#print axioms Panel.rank_two
end Bounds558.Thirteen
