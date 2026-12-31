import ErdosGraph3.GapTraceBinomial

/-!
# The generating function of closed degrees on a clique

A vertex contributes p² for each member of B outside its
open blue neighbourhood. Split at one member of B into a
term on the full domain and one on its blue neighbours.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

def ball (G : SimpleGraph V) (S : Finset V) (x : V) :=
  S.filter fun y => ¬ Gᶜ.Adj x y

def mass (G : SimpleGraph V) (S B : Finset V) (p : ℝ) :=
  ∑ y ∈ S, (p^2)^#(ball G B y)

lemma split_point (G : SimpleGraph V) (p : ℝ) (i : x ∉ B) (y : V) :
    (p^2)^#(ball G (insert x B) y) = p^2 * (p^2)^#(ball G B y) +
      (1-p^2)*(if Gᶜ.Adj x y then (p^2)^#(ball G B y) else 0) := by
  unfold ball
  rw [filter_insert]
  by_cases e : Gᶜ.Adj x y
  · rw [if_neg (not_not.mpr e.symm),if_pos e]
    ring
  have h : ¬ Gᶜ.Adj y x := fun j => e j.symm
  rw [if_pos h,if_neg e,card_insert_of_notMem (fun j => i (mem_filter.mp j).1),pow_succ']
  ring

lemma split (G : SimpleGraph V) (S : Finset V) (p : ℝ) (i : x ∉ B) :
    mass G S (insert x B) p = p^2 * mass G S B p +
      (1-p^2)*mass G (S.filter (Gᶜ.Adj x)) B p := by
  simp only [mass,split_point G p i,sum_add_distrib,sum_filter,mul_sum]

lemma blend (q : 0 < p) (m n : ℕ) :
    p^2 * ((1+p)^m * (1+p⁻¹)^(n+1)) +
      (1-p^2)*((1+p)^m * (1+p⁻¹)^n) =
      (1+p)^(m+1) * (1+p⁻¹)^n := by
  rw [pow_succ (1+p⁻¹),pow_succ (1+p)]
  have u := congrArg (fun z => z * (p * (1+p)^m * (1+p⁻¹)^n))
    (mul_inv_cancel₀ q.ne')
  linarith only [u]
#print axioms split
#print axioms blend
end RamseyGaps.Trace
