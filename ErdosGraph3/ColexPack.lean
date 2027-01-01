import ErdosGraph3.ColexLight

/-!
# Packing sparse clique blocks

The union of a maximal disjoint packing hits every clique
of the prescribed size. Retain the incidence estimate for
all test sets, including ones chosen after the packing.
-/

noncomputable section
namespace Bounds545
open Finset SimpleGraph Real Bounds87 RamseyGaps Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A P : Finset V} {S T B U X Y Q : Finset W} {x y : W}
  {k r f n m t d b a i j z h N : ℕ} {p q ε c : ℝ}

open RamseyGaps.Trace

lemma block (l : ¬Limited C S k) :
    ∃ T ⊆ S, C.IsClique (T : Set W) ∧ #T = k+1 := by
  unfold Limited at l
  push Not at l
  obtain ⟨B,u,c,h⟩ := l
  obtain ⟨T,v,z⟩ := exists_subset_card_eq (show k+1 ≤ #B from h)
  exact ⟨T,v.trans u,fun _ i _ j e => c (v i) (v j) e,z⟩

def Packed (C : SimpleGraph W) (U : Finset W) (k d z : ℕ) :=
  ∀ B : Finset W, k * ∑ x ∈ U, #(ball C B x) ≤ #U * (d*#B + k*z)

theorem Light.pack (h : Light C S (k+1) d z) :
    ∃ U ⊆ S, Limited C (S \ U) k ∧ Packed C U (k+1) d z := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases g : Limited C S k
    · exact ⟨∅,empty_subset _,by simpa,fun _ => by simp⟩
    obtain ⟨T,v,c,t⟩ := block g
    have j : S \ T ⊂ S := by
      have r := card_sdiff_add_card_eq_card v
      exact Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e => by rw [e] at r; omega⟩
    obtain ⟨U,u,l,p⟩ := ih _ j (fun _ b => h _ (b.trans sdiff_subset))
    have e : Disjoint T U := disjoint_left.mpr fun _ i m => (mem_sdiff.mp (u m)).2 i
    refine ⟨T ∪ U,union_subset v (u.trans sdiff_subset),l.restrict ?_,fun B => ?_⟩
    · intro x a
      obtain ⟨i,b⟩ := mem_sdiff.mp a
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨i,fun y => b (mem_union_left _ y)⟩,
        fun y => b (mem_union_right _ y)⟩
    rw [sum_union e,card_union_of_disjoint e,t,mul_add,add_mul (k+1) #U]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h T v c t B)) (p B)

#print axioms block
#print axioms Light.pack
end Bounds545
