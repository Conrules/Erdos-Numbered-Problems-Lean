import ErdosGraph3.PiecesCost

/-!
# Reducing both Ramsey targets in a red neighbourhood

The active target S need only occupy half the host Y.
If D is the maximum red degree in Y, retain the vertices
of S with full target degree exceeding |Y|/(3D).
This retains at most 6mD/|Y| vertices. Their copy may use
the entire host or a single red neighbourhood.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable [Fintype W]

def retained (H : SimpleGraph W) (S : Finset W) (n d : ℕ) :=
  S ∩ core H n d

lemma retained_size [DecidableRel H.Adj] (count : #H.edgeFinset ≤ m)
    (S : Finset W) (n d : ℕ) :
    #(retained H S n d)*n ≤ 6*m*d := by
  have v : #(retained H S n d) ≤ #(core H n d) := card_le_card inter_subset_right
  linarith only [Nat.mul_le_mul_right n v,core_volume H n d,Nat.mul_le_mul_left d count]

lemma extend_retained (red : ∀ y ∈ Y, deg R Y y ≤ d) (order : 2*#S ≤ #Y)
    (fit : Fits H R (retained H S (#Y) d) Y) : Fits H R S Y := by
  apply fit.extend inter_subset_left red
  intro T sub large ne
  obtain ⟨x,hx,out⟩ := not_subset.mp (show ¬ T ⊆ retained H S (#Y) d from
    fun e => ne (Subset.antisymm e large))
  have h : 3 * d * deg H univ x ≤ #Y := le_of_not_gt (fun q =>
    out (mem_inter.mpr ⟨sub hx,mem_filter.mpr ⟨mem_univ _,q⟩⟩))
  refine ⟨x,hx,out,?_⟩
  linarith only [Nat.mul_le_mul_right d (deg_mono H (subset_univ T) x),
    card_le_card sub,order,h,Nat.zero_le (#Y)]

lemma retained_fraction [DecidableRel H.Adj] (count : #H.edgeFinset ≤ m)
    (scale : 6*a*m ≤ n) (np : 0 < n) (S : Finset W) (d : ℕ) :
    a*#(retained H S n d) ≤ d := by
  apply le_of_mul_le_mul_right _ np
  linarith only [Nat.mul_le_mul_left a (retained_size count S n d),Nat.mul_le_mul_right d scale]

lemma retained_clique [DecidableRel H.Adj] (count : #H.edgeFinset ≤ m)
    (np : 0 < n) (small : 36*c*m^2*d^2 ≤ n^3) (S : Finset W) :
    c*(#(retained H S n d))^2 ≤ n := by
  apply le_of_mul_le_mul_right _ (Nat.pow_pos (n := 2) np)
  linarith only [Nat.mul_le_mul_left c (Nat.pow_le_pow_left (retained_size count S n d) 2),small]

#print axioms retained_size
#print axioms extend_retained
#print axioms retained_fraction
#print axioms retained_clique
end Bounds568
