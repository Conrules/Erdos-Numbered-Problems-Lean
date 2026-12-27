import ErdosGraph3.LatinStar

/-!
# Exact contribution of a pair of rows to all centre sums

Let L be the number of common-colour neighbours of a distinct
pair and M the number of monochromatic triangles through it.
Summing the completed row distances over eligible centres gives
L(n-L)-2M. The 2M term comes from the two diagonal entries.
-/

noncomputable section
namespace Bounds811.Latin
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {c : V → V → I} {d : ℕ} {x r p : V}

def mono (c : V → V → I) (x r : V) :=
  #{p | same c x r p ∧ c x p = c x r}

private theorem count_same (c : V → V → I) (x r : V) :
    (∑ p, if same c x r p then (1:ℕ) else 0) = agreement c x r := by
  rw [sum_boole,Nat.cast_id]
  unfold agreement same
  congr 3

private theorem exact_distance (h : Balanced c d) (ne : x ≠ r)
    (eq : same c x r p) :
    distance c x r p + agreement c x r +
      2*(if c x p = c x r then 1 else 0) = Fintype.card V := by
  obtain ⟨xp,rp,q⟩ := eq
  let m : ℕ := if c x p = c x r then 1 else 0
  have piece (y : V) : clash (fill c p) x r y + (if same c x r y then (1:ℕ) else 0) +
      (if x = y then m else 0) + (if r = y then m else 0) = 1 := by
    by_cases a : x = y
    · subst y
      simp only [same,clash,fill,ne_eq,not_true_eq_false,false_and,if_true,
        if_neg (Ne.symm ne),h.symm r x,m]
      split <;> rfl
    by_cases b : r = y
    · subst y
      simp only [same,clash,fill,ne_eq,not_true_eq_false,if_true,
        if_neg ne,← q,m]
      split_ifs <;> grind
    unfold same clash fill
    rw [if_neg a,if_neg b,if_neg a,if_neg b]
    split_ifs <;> grind
  have tot := sum_congr (s₁ := univ) rfl (fun y _ => piece y)
  simp only [sum_add_distrib,count_same,sum_ite_eq,mem_univ,if_true,
    sum_const,smul_eq_mul,card_univ,mul_one] at tot
  have none : clash (fill c p) x r p = 0 := by
    simp [clash,fill,xp,rp,q]
  rw [← sum_erase_add _ _ (mem_univ p),none] at tot
  change distance c x r p + agreement c x r + 2*m = _
  unfold distance
  omega

theorem fibre (h : Balanced c d) (ne : x ≠ r) :
    (∑ p, pay c x r p) + (agreement c x r)^2 + 2*mono c x r =
      Fintype.card V * agreement c x r := by
  let l := agreement c x r
  have a (p : V) : pay c x r p + l * (if same c x r p then 1 else 0) +
      2 * (if same c x r p ∧ c x p = c x r then 1 else 0) =
      Fintype.card V * (if same c x r p then 1 else 0) := by
    by_cases eq : same c x r p
    · simp only [pay,eq,true_and,if_true,mul_one,l]
      exact exact_distance h ne eq
    · simp [eq,pay]
  have t := sum_congr (s₁ := univ) rfl (fun p _ => a p)
  simp only [sum_add_distrib,← mul_sum,count_same,l] at t
  rw [sq]
  have toMono : (∑ p, if same c x r p ∧ c x p = c x r then (1:ℕ) else 0) =
      mono c x r := by rw [sum_boole,Nat.cast_id]; rfl
  rwa [toMono] at t

#print axioms fibre
end Bounds811.Latin
