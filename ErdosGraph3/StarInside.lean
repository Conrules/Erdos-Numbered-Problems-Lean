import ErdosGraph3.StarPairs

/-!
# The ordered edge count on small subsets

On a set of at most four vertices the ordered count is at most
eight. Pair counting first gives nine, and the ordered count is
even by symmetry.
-/

noncomputable section
namespace Bounds552
open Finset SimpleGraph
open scoped Classical
variable {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V}

def inside (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) := ∑ x ∈ S, hit G S x

theorem inside_insert {x : V} (hx : x ∉ S) (G : SimpleGraph V) [DecidableRel G.Adj] :
    inside G (insert x S) = inside G S + 2 * hit G S x := by
  unfold inside
  have a (y : V) : hit G (insert x S) y = M G y x + hit G S y := sum_insert hx
  rw [sum_insert hx,a]
  have f : M G x x = 0 := by simp [M]
  have e : ∑ y ∈ S, M G y x = hit G S x := by
    refine sum_congr rfl fun i _ => ?_
    simp [M,G.adj_comm x i]
  simp_rw [a]
  rw [f,sum_add_distrib,e]
  ring

variable [Fintype V]

theorem inside_even (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ k : ℕ, inside G S = 2*(k : ℝ) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [inside]⟩
  | insert x S hx ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k + #(S ∩ G.neighborFinset x),?_⟩
    rw [inside_insert hx,hk,hit_card,Nat.cast_add,mul_add]

theorem inside_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    0 ≤ inside G S := by
  obtain ⟨k,e⟩ := inside_even G S
  rw [e]
  positivity

theorem inside_easy (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    inside G S ≤ (#S : ℝ)*((#S : ℝ)-1) := by
  rw [inside,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i hi => ?_
  have e : S ∩ G.neighborFinset i ⊆ S.erase i := by
    intro x hx
    rw [mem_inter,mem_neighborFinset] at hx
    exact mem_erase.mpr ⟨hx.2.ne.symm,hx.1⟩
  have a := Nat.cast_le (α := ℝ) |>.mpr (card_le_card e)
  rwa [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one,← hit_card] at a

theorem Thin.inside_four (h : Thin G) (s : #S ≤ 4) : inside G S ≤ 8 := by
  have a (x : V) : 4*hit G S x ≤ hit G S x*(hit G S x-1)+6 := by
    rw [hit_card]
    set k := #(S ∩ G.neighborFinset x)
    rcases show (k : ℝ) ≤ 2 ∨ 3 ≤ (k : ℝ) by exact_mod_cast (show k ≤ 2 ∨ 3 ≤ k by omega)
      with l|l
    · nlinarith
    · nlinarith
  have t := sum_le_sum (s := S) (fun x _ => a x)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at t
  obtain ⟨k,e⟩ := inside_even G S
  have p : (#S : ℝ) ≤ 4 := by exact_mod_cast s
  have q : (#S : ℝ)*((#S : ℝ)-1) ≤ 12 := by nlinarith [Nat.cast_nonneg (α := ℝ) #S]
  have u := (h.pairs S S).trans q
  rw [e]
  unfold inside at e
  have k' : k < 5 := by
    have d : (k : ℝ) < 5 := by linarith only [t,e,p,u]
    exact_mod_cast d
  have l : (k : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ k'
  linarith only [l]

#print axioms Thin.inside_four
end Bounds552
