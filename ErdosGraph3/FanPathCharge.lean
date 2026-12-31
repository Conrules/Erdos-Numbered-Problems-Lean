import ErdosGraph3.FanPathWeights

/-!
# The product bound at nonexceptional pairs

A pair with j common neighbours can pay ⌊12/j⌋ per common
neighbour. At a centre where neither orientation was reserved
as exceptional, j is at most three, and this amount covers
the product of the two incidence weights.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

def price (G : SimpleGraph V) (y z : V) : ℕ := 12 / #(joint G y z)

lemma price_bound (G : SimpleGraph V) (y z : V) :
    #(joint G y z) * price G y z ≤ 12 := Nat.mul_div_le _ _

lemma charges (tid : Tidy G t) (no : ¬fan ⊑ G) (xy : G.Adj x y) (xz : G.Adj x z)
    (f : z ∉ exceptions G t x y) (g : y ∉ exceptions G t x z) :
    weight G t x y * weight G t x z ≤ (price G y z:ℝ) := by
  have v : 1 ≤ #(joint G y z) :=
    card_pos.mpr ⟨x,mem_joint.mpr ⟨xy.symm,xz.symm⟩⟩
  by_cases e : #(joint G y z) = 1
  · rw [price,e,Nat.div_one,Nat.cast_ofNat]
    exact at_most G t x y z
  obtain ⟨yz,i,j,k,l⟩ := clean f
  obtain ⟨_,a,b,c,d⟩ := clean g
  have q : 2 ≤ #(joint G y z) := by omega
  have r : 2 ≤ #(joint G z y) := by rwa [joint_comm]
  obtain ⟨u,p,_⟩ := bar_exists xy (mem_row.mpr ⟨xz,yz,q⟩)
    (S := {x}) (by simp) (by simp)
  have A := forward tid no p (many_of_clean p q i) (many_of_clean p.flip r a)
  have B := forward tid no p.flip (many_of_clean p.flip r a) (many_of_clean p q i)
  by_cases two : #(joint G y z) = 2
  · rw [price,two,show (12:ℕ)/2 = 6 by decide,Nat.cast_ofNat]
    exact price_two A B (not_both tid no p l d)
  have m : 3 ≤ #(joint G y z) := by omega
  have n : 3 ≤ #(joint G z y) := by rwa [joint_comm]
  by_cases three : #(joint G y z) = 3
  · rw [price,three,show (12:ℕ)/3 = 4 by decide,Nat.cast_ofNat]
    exact price_three A B (neither tid no p l (many_of_clean p.flip n b))
      (neither tid no p.flip d (many_of_clean p m j))
  exact (no_four tid no p (many_of_clean p (by omega) k)
    (many_of_clean p.flip (by rw [joint_comm]; omega) c)).elim

def loss (G : SimpleGraph V) (t : ℕ) (x y z : V) : ℕ :=
  if z ∈ exceptions G t x y then 12 else 0

lemma loss_row (tid : Tidy G t) (x y : V) :
    ∑ z ∈ ns G x, loss G t x y z ≤ 396*t := by
  unfold loss
  rw [← sum_filter,sum_const,smul_eq_mul]
  have q : (ns G x).filter (fun z => z ∈ exceptions G t x y) ⊆ exceptions G t x y :=
    fun _ h => (mem_filter.mp h).2
  have := (card_le_card q).trans (exception_bound tid x y)
  omega

lemma account (tid : Tidy G t) (no : ¬fan ⊑ G) (xy : G.Adj x y) (xz : G.Adj x z) :
    weight G t x y * weight G t x z ≤
      (price G y z:ℝ) + loss G t x y z + loss G t x z y := by
  by_cases f : z ∈ exceptions G t x y
  · rw [loss,if_pos f,Nat.cast_ofNat]
    linarith only [at_most G t x y z,Nat.cast_nonneg (α := ℝ) (price G y z),
      Nat.cast_nonneg (α := ℝ) (loss G t x z y)]
  by_cases g : y ∈ exceptions G t x z
  · rw [loss,if_neg f,loss,if_pos g,Nat.cast_zero,Nat.cast_ofNat]
    linarith only [at_most G t x y z,Nat.cast_nonneg (α := ℝ) (price G y z)]
  simpa only [loss,if_neg f,if_neg g,Nat.cast_zero,add_zero] using charges tid no xy xz f g

#print axioms price_bound
#print axioms charges
#print axioms loss_row
#print axioms account
end Bounds766.Fan
