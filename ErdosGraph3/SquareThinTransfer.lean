import ErdosGraph3.SquareThinProduce

/-!
# A finite comparison of Erdős 159 and 667

When n is below R(C₄,Kₖ₊₁), a witness and a suitable switching
give an upper bound on H(4,3,n) in terms of k and log n.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

open Bounds159.Weight (f unit shifted excess_eq)
open Bounds87 (hit_upper)

theorem transfer {G : SimpleGraph (Fin n)} (h : Thin G) (g : Limited Gᶜ univ k)
    (a : 1 ≤ b) (l : n ≤ 2^b) :
    H 4 3 n * f 2 (2*b) ≤ (k:ℝ) := by
  by_contra! t
  obtain ⟨J,_,i,j,u⟩ := thinning h g a (by simpa using l) t
  have v := (local_iff (by decide : 3+3 = (4:ℕ).choose 2)).mpr (local_cap i j)
  have w : ∀ C : SimpleGraph (Fin n), LocallyDense 4 3 C → ¬ C.CliqueFree (H 4 3 n) :=
    Nat.findGreatest_spec
      (P := fun m => ∀ C : SimpleGraph (Fin n), LocallyDense 4 3 C → ¬ C.CliqueFree m)
      (Nat.zero_le n) fun C _ e => e ∅ ⟨by simp,rfl⟩
  exact w Jᶜ v u

lemma ramsey_transfer (e : n < R4 (k+1)) (a : 1 ≤ b) (l : n ≤ 2^b) :
    H 4 3 n * f 2 (2*b) ≤ (k:ℝ) := by
  have u : ∃ G : SimpleGraph (Fin n), ¬ cycleGraph 4 ⊑ G ∧
      ¬ completeGraph (Fin (k+1)) ⊑ Gᶜ := by
    by_contra z
    refine e.not_ge (hit_upper fun C => ?_)
    by_contra w
    exact z ⟨C,not_or.mp w⟩
  obtain ⟨G,i,j⟩ := u
  refine transfer (thin_of_no_cycle i) ?_ a l
  rw [limited_iff]
  by_contra v
  rw [not_cliqueFree_iff_top_isContained] at v
  exact j v

theorem binary (e : n < R4 (k+1)) (a : 1 ≤ b) (l : n ≤ 2^b) :
    H 4 3 n ≤ (2*b+1)*k := by
  have u := mul_le_mul_of_nonneg_left (unit 2 (2*b))
    (Nat.cast_nonneg (α := ℝ) (H 4 3 n))
  have v := mul_le_mul_of_nonneg_left (ramsey_transfer e a l)
    (show 0 ≤ (↑(2*b:ℕ):ℝ)+1 by positivity)
  have z : (H 4 3 n:ℝ) ≤ (↑(2*b:ℕ)+1:ℝ)*k := by linarith only [u,v]
  exact_mod_cast z
#print axioms transfer
#print axioms ramsey_transfer
#print axioms binary
end Bounds667.Square
