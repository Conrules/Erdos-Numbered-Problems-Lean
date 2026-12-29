import ErdosGraph3.SparseRankPrune

/-!
# A deterministic payoff and its exact expectation

A high score pays both for deleting denser configurations and
for the weighted independent set argument on the remaining
tight configurations. Linearity needs no independence between
the events that different configurations occur.
-/

noncomputable section
namespace Bounds766.Rank
open Finset Bounds766.Occupancy
open scoped Classical

variable {V : Type*} {a b r k n m d s t : ℕ} {A B U S P Q : Finset (Finset V)}
  {e f g : Finset V}

variable {δ L p c : ℝ}

def score (a b r : ℕ) (U : Finset (Finset V)) (L δ : ℝ) (S : Finset (Finset V)) :=
  #S*L*δ - charges (over a b r (r+b) U) (fun A => #A) S * L*δ -
    16*((a+1:ℕ):ℝ)*charges (ties a b r (r+b) U) (fun A => δ^#A) S

theorem payoff (w : S ⊆ U) (d : ¬a ∣ b) (t : 0 < b)
    (l : 16*((a+1:ℕ):ℝ) ≤ L) (e : Real.exp (-L) = δ) :
    ∃ I ⊆ U, Strict a b r (r+b) I ∧ score a b r U L δ S ≤ 22*((a+1:ℕ):ℝ)*L*#I := by
  let X := over a b r (r+b) U
  let P := prune X S
  have u : Mild a b r (3*(r+b)) P := prune_mild w
  have s : P ⊆ S := prune_sub _ _
  obtain ⟨I,i,f,h⟩ := (u.small_atoms d t).extract (by omega) l e
  refine ⟨I,(i.trans s).trans w,u.strict i f,?_⟩
  have g := (Real.exp_pos _).trans_eq e
  have z : 0 ≤ L := (show 0 ≤ 16*((a+1:ℕ):ℝ) by positivity).trans l
  have j := mul_le_mul_of_nonneg_right (prune_cost X S) (show 0 ≤ L*δ by positivity)
  have y := mul_le_mul_of_nonneg_left (atoms_le_charges (a := a) (b := b) (r := r)
    (k := r+b) w s g.le) (show 0 ≤ 16*((a+1:ℕ):ℝ) by positivity)
  unfold score
  dsimp only [P,X] at h j y
  linarith only [h,j,y]

def badCost (a b r : ℕ) (U : Finset (Finset V)) (p : ℝ) :=
  ∑ A ∈ over a b r (r+b) U, p^#A * #A

def tieCost (a b r : ℕ) (U : Finset (Finset V)) (q : ℝ) :=
  ∑ A ∈ ties a b r (r+b) U, q^#A

theorem mean (a b r : ℕ) (U : Finset (Finset V)) (p L δ : ℝ) :
    (∑ S ∈ U.powerset, prob p U S * score a b r U L δ S) =
      #U*p*L*δ - badCost a b r U p * L*δ - 16*((a+1:ℕ):ℝ)*tieCost a b r U (p*δ) := by
  have o := expected_charges (U := U) (H := over a b r (r+b) U) p (fun A => #A)
    (fun _ h => (mem_over.mp h).1)
  have q := expected_charges (U := U) (H := ties a b r (r+b) U) p (fun A => δ^#A)
    (fun _ h => (mem_ties.mp h).1)
  have m (S : Finset (Finset V)) : prob p U S * score a b r U L δ S =
      prob p U S * #S * L * δ -
        prob p U S * charges (over a b r (r+b) U) (fun A => #A) S * L * δ -
        16*((a+1:ℕ):ℝ)*(prob p U S *
          charges (ties a b r (r+b) U) (fun A => δ^#A) S) := by unfold score; ring
  simp only [m,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,expected_size,o,q,
    badCost,tieCost,mul_pow]

theorem sample_bound (U : Finset (Finset V)) (p₀ : 0 ≤ p) (p₁ : p ≤ 1)
    (d : ¬a ∣ b) (t : 0 < b) (l : 16*((a+1:ℕ):ℝ) ≤ L) (e : Real.exp (-L) = δ) :
    ∃ I ⊆ U, Strict a b r (r+b) I ∧
      #U*p*L*δ - badCost a b r U p * L*δ - 16*((a+1:ℕ):ℝ)*tieCost a b r U (p*δ) ≤
      22*((a+1:ℕ):ℝ)*L*#I := by
  obtain ⟨S,w,h⟩ := choose_sample p₀ p₁ U (score a b r U L δ)
  obtain ⟨I,m,g,q⟩ := payoff w d t l e (r := r)
  exact ⟨I,m,g,(mean ..).ge.trans (h.trans q)⟩

#print axioms payoff
#print axioms mean
#print axioms sample_bound
end Bounds766.Rank
