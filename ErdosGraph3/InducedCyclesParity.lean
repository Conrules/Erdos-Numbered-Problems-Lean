import ErdosGraph3.InducedCyclesReduction

/-!
# Xor and weighted incidence inequalities

Two even edge sets give a third by symmetric difference.
For three sets with empty intersection we can charge their weights
and that of their xor at most twice to the ambient family.
-/

noncomputable section
namespace Bounds614.Cycles
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

lemma xor_sub (a : J ⊆ F) (b : K ⊆ F) : J ∆ K ⊆ F :=
  symmDiff_subset_union.trans (union_subset a b)

lemma Euler.xor (a : Euler J) (b : Euler K) : Euler (J ∆ K) := by
  intro x
  let A := J.filter (x ∈ ·)
  let B := K.filter (x ∈ ·)
  have h : (J ∆ K).filter (x ∈ ·) = (A ∪ B) \ (A ∩ B) := by
    ext e
    simp only [mem_filter,mem_symmDiff,A,B,mem_sdiff,mem_union,mem_inter]
    tauto
  have q := card_union_add_card_inter A B
  obtain ⟨t,l⟩ := a x
  obtain ⟨u,v⟩ := b x
  change #A = t+t at l
  change #B = u+u at v
  rw [inc,h,card_sdiff_of_subset (show A ∩ B ⊆ A ∪ B from
    inter_subset_left.trans subset_union_left)]
  exact ⟨t+u-#(A ∩ B),by omega⟩

def term (z : V) (J : Finset (Finset V)) (e : Finset V) : ℕ :=
  if e ∈ J then cost z e else 0

lemma terms (z : V) (i : J ⊆ H) :
    ∑ e ∈ H, term z J e = weight z J := by
  unfold term weight
  rw [←sum_filter,show H.filter (· ∈ J) = J by
    ext e
    exact mem_filter.trans (and_iff_right_of_imp (fun j => i j))]

lemma triangle (z : V) (a : J ⊆ H) (b : K ⊆ H) :
    weight z J + weight z K + weight z (J ∆ K) ≤ 2*weight z H := by
  rw [←terms z a,←terms z b,←terms z (xor_sub a b),←sum_add_distrib,←sum_add_distrib,
    weight,mul_sum]
  apply sum_le_sum
  intro e _
  by_cases i : e ∈ J <;> by_cases j : e ∈ K <;>
    simp [term,mem_symmDiff,i,j] <;> omega

lemma four (z : V) (a : J ⊆ H) (b : K ⊆ H) (c : L ⊆ H)
    (h : ∀ e ∈ J, e ∈ K → e ∉ L) :
    weight z J + weight z K + weight z L + weight z (J ∆ K ∆ L) ≤
      2*weight z H := by
  rw [←terms z a,←terms z b,←terms z c,←terms z (xor_sub (xor_sub a b) c),
    ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,weight,mul_sum]
  apply sum_le_sum
  intro e _
  specialize h e
  by_cases i : e ∈ J <;> by_cases j : e ∈ K <;> by_cases l : e ∈ L <;>
    simp [term,mem_symmDiff,i,j,l] at h ⊢ <;> omega

#print axioms Euler.xor
#print axioms triangle
#print axioms four
end Bounds614.Cycles
