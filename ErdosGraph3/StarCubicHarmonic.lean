import ErdosGraph3.StarCubicAverage

/-!
# Equitable partition by defect components

Since A commutes with D, A maps functions constant on
components to functions of the same kind. The maximum
principle proves this directly, including integer neighbour
counts into every component.
-/

noncomputable section
namespace Bounds552.Cubic
open Finset SimpleGraph Real
open scoped Classical

open Matrix
variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y z : V}

variable {B : Matrix V V ℝ}

variable [DecidableRel G.Adj] {m : ℕ}

lemma constant (h : Near G m 3) (p : M (gap G) * B = (3:ℝ) • B)
    (i : z ∈ cell G x) (y : V) : B z y = B x y := by
  obtain ⟨a,u,v⟩ := exists_max_image (cell G x) (fun w => B w y)
    (show (cell G x).Nonempty from ⟨x,self G x⟩)
  have r (w : V) (g : w ∈ cell G x) : B w y = B a y := by
    have f : (gap G).Reachable a w := (in_cell.mp u).symm.trans (in_cell.mp g)
    have j : ∀ i j, (gap G).Adj i j → i ∈ cell G x ∧ B i y = B a y →
        j ∈ cell G x ∧ B j y = B a y := by
      rintro i j e ⟨q,t⟩
      have b (l : V) (hl : l ∈ (gap G).neighborFinset i) : l ∈ cell G x :=
        in_cell.mpr ((in_cell.mp q).trans (((gap G).mem_neighborFinset _ _).mp hl).reachable)
      have k := ((gap G).mem_neighborFinset _ _).mpr e
      refine ⟨b j k,?_⟩
      by_contra l
      have s : ∑ z ∈ (gap G).neighborFinset i, B z y <
          ∑ _z ∈ (gap G).neighborFinset i, B a y := by
        refine sum_lt_sum (fun z hz => v z (b z hz)) ?_
        exact ⟨j,k,lt_of_le_of_ne (v j (b j k)) l⟩
      have g' := congrFun (congrFun p i) y
      rw [M,(gap G).adjMatrix_mul_apply,Matrix.smul_apply,smul_eq_mul] at g'
      rw [g',t,sum_const,nsmul_eq_mul,card_neighborFinset_eq_degree,h.missing] at s
      norm_num at s
    exact (spread (p := fun w => w ∈ cell G x ∧ B w y = B a y) j f ⟨u,rfl⟩).2
  exact (r z i).trans (r x (self _ _)).symm

lemma AE_fixed (h : Near G m 3) :
    M (gap G) * (M G * E G) = (3:ℝ) • (M G * E G) := by
  rw [← mul_assoc,h.commute.symm,mul_assoc,D_E h,Matrix.mul_smul]

lemma EAE (h : Near G m 3) : E G * (M G * E G) = M G * E G :=
  average fun _ y _ i => constant h (AE_fixed h) i y

lemma hits_same (h : Near G m 3) (i : z ∈ cell G x) (y : V) :
    hit G (cell G y) z = hit G (cell G y) x := by
  have a := constant h (AE_fixed h) i y
  rw [A_E,A_E] at a
  exact mul_right_cancel₀ (inv_ne_zero (cell_pos G y).ne') a
#print axioms constant
#print axioms EAE
#print axioms hits_same
end Bounds552.Cubic
