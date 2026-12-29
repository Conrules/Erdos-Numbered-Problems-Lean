import ErdosGraph3.CubeChromaIdentity

/-!
# Regular base models for two colors

At an integral missing degree a ≤ n/4 the earlier dense
construction is regular at every word. Its two ordered square
counts, including the diagonal, are (n−a)(n−3a) and a².
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Chroma

open Bounds86.Shape Bounds86.Dense

variable {n m : ℕ} {f g : Rules (Fin n)} {i j : Fin n} {x : Finset (Fin n)}
  {b u v : ℝ}

theorem tight_face (a b c d : Prop) (h : localGap a b c d = 0) :
    ind ((a ∧ b) ∧ c ∧ d) =
      ind a * ind c - ind a * (1-ind d) - ind c * (1-ind b) ∧
    ind ((¬a ∧ ¬b) ∧ ¬c ∧ ¬d) = (1-ind a)*(1-ind c) := by
  by_cases t : a <;> by_cases u : b <;> by_cases v : c <;> by_cases w : d <;>
    norm_num [localGap,ind,t,u,v,w] at h <;> norm_num [ind,t,u,v,w]

theorem tight_pair (t : Tight f) (i j : Fin n) (x : Finset (Fin n)) :
    ind (both f i j x) =
      edge f i x * edge f j x - edge f i x * (1-edge f j (toggle i x)) -
        edge f j x * (1-edge f i (toggle j x)) ∧
    ind (both (other f) i j x) = (1-edge f i x)*(1-edge f j x) := by
  simp only [both,twin_iff,other_one]
  exact tight_face _ _ _ _ (t i j x)

theorem regular_tight {a : ℕ} (h : Blind univ f) (t : Tight f) (e : ∀ x, holes f x = a) :
    Regular f (n-2*(a:ℝ)) (((n:ℝ)-a)*(n-3*(a:ℝ))) ((a:ℝ)^2) := by
  have p (x) : ∑ i, edge f i x = (n:ℝ)-a := by rw [missing,e]
  have q (x) : ∑ i, (1-edge f i x) = (a:ℝ) := by
    simp only [sum_sub_distrib,p,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    ring
  refine ⟨h,fun x => ?_,fun x => ?_,fun x => ?_⟩
  · rw [height_eq,p]; ring
  · have r (i j) := (tight_pair t i j x).1
    simp only [tally,r,sum_sub_distrib]
    rw [sum_comm (f := fun i j => edge f j x * (1-edge f i (toggle j x)))]
    simp only [← mul_sum,← sum_mul,q,p]
    ring
  have r (i j) := (tight_pair t i j x).2
  simp only [tally,r,← mul_sum,← sum_mul,q,sq]

theorem base {a : ℕ} (h : 4*a ≤ n) :
    Regular (liftRule n (4*a)) (n-2*(a:ℝ)) (((n:ℝ)-a)*(n-3*(a:ℝ))) ((a:ℝ)^2) := by
  apply regular_tight (lift_blind _ _) ((tight_iff (lift_blind _ _)).mpr (consistent _ _))
  intro x
  rw [holes_eq,line_card h]
  omega

end Chroma

#print axioms Chroma.tight_pair
#print axioms Chroma.regular_tight
#print axioms Chroma.base
end Bounds86
