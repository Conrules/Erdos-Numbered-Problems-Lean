import ErdosGraph3.GapBiasedMass

/-!
# Mass before checking the new constraints

The two possible extensions are disjoint and have
weights in ratio w to one.
-/

noncomputable section
namespace RamseyGaps.Biased
open Finset Real RamseyGaps.Local
open scoped Classical

variable {V : Type} {F H C D : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b c d r s : ℕ} {a w z : ℝ}

lemma extension_sum (F H : Finset (Finset V)) (w : ℝ) (i : x ∈ S) :
    mass w S (extend F H (S.erase x) x) = (w+1)*value F H w (S.erase x) := by
  let C := valid F H (S.erase x)
  have l : ∀ T ∈ C, x ∉ T := fun _ j a => notMem_erase x S ((mem_valid.mp j).1 a)
  have g : Disjoint C (C.image (insert x)) := by
    apply disjoint_left.mpr
    intro T u v
    obtain ⟨A,_,rfl⟩ := mem_image.mp v
    exact l _ u (mem_insert_self _ _)
  have j : Set.InjOn (insert x) (C : Set (Finset V)) := by
    intro T h U k e
    simpa only [erase_insert (l T h),erase_insert (l U k)] using
      congrArg (fun A : Finset V => A.erase x) e
  have a : ∑ T ∈ C, wt w S T = w * value F H w (S.erase x) := by
    rw [value,mass,mul_sum]
    refine sum_congr rfl fun T h => ?_
    have m := card_le_card (mem_valid.mp h).1
    rw [wt,wt,show #S - #T = #(S.erase x)-#T+1 by
      have := card_erase_add_one i
      omega,pow_succ']
  have b : ∑ T ∈ C, wt w S (insert x T) = value F H w (S.erase x) := by
    refine sum_congr rfl fun T h => ?_
    rw [wt,wt,card_insert_of_notMem (l _ h),←card_erase_add_one i,Nat.add_sub_add_right]
  rw [mass,extend,sum_union g,sum_image j,a,b,add_mul,one_mul]
#print axioms extension_sum
end RamseyGaps.Biased
