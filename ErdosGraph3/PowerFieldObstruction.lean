import ErdosGraph3.PowerFieldWindows
import ErdosGraph3.BipartiteCountCheck

/-!
# A uniform test for small fixed-pattern extremal numbers

A graph of extremal number smaller than c n√n has to embed
both in a large bipartite graph and in the low-codegree
field graph. The threshold for n depends only on c and t.
Combine these constraints with the test on both shore sizes.
-/

noncomputable section
namespace Bounds766.Powers
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Bounds766.Seven Bounds766.CosetGraph Filter Real
open scoped Topology ENat
variable {n p r t k : ℕ} {c a : ℝ}

lemma quarter (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c*n*√(n:ℝ) ≤ ((n^2/4 : ℕ):ℝ) := by
  have g : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (4:ℕ),g.eventually (eventually_ge_atTop (8*c))] with n h u
  have big : 16 ≤ n^2 := Nat.pow_le_pow_left h 2
  have q : (n:ℝ)^2 ≤ 8*((n^2/4 : ℕ):ℝ) := by
    exact_mod_cast (show n^2 ≤ 8*(n^2/4) by omega)
  have p := mul_le_mul_of_nonneg_right u (show 0 ≤ (n:ℝ)*√(n:ℝ) by positivity)
  linarith only [q,p,congrArg (fun z : ℝ => (n:ℝ)*z)
    (sq_sqrt (Nat.cast_nonneg (α := ℝ) n))]

theorem necessary (ht : 0 < t) (h : c < √(t:ℝ)/2) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, ∀ H : SimpleGraph (Fin k),
      (extremalNumber n H:ℝ) < c*n*√(n:ℝ) → H.IsBipartite ∧ PairCap H t := by
  filter_upwards [quarter c,hosts ht h] with n q v
  obtain ⟨J,b,w⟩ := v
  intro k H u
  have f : extremalNumber n H < n^2/4 := by exact_mod_cast u.trans_le q
  refine ⟨FieldGraph.bipartite_of_fit f,pair_of_copy b ?_⟩
  by_contra z
  exact (u.trans_le w).not_ge (by exact_mod_cast free_le (show H.Free J from z))

theorem lower_by_check (ht : 0 < t) (h : c < √(t:ℝ)/2) :
    ∀ᶠ n : ℕ in atTop, ∀ k l m : ℕ, Count.Check 1 t k m → m ≤ l → l ≤ k.choose 2 →
      c*n*√(n:ℝ) ≤ (minExtremalNumber n k l).toNat := by
  filter_upwards [necessary ht h] with n test
  intro k l m ok p q
  obtain ⟨H,e,v⟩ := minimum n q
  rw [← v,ENat.toNat_natCast]
  by_contra! bad
  obtain ⟨b,u⟩ := test k H bad
  have z := (Count.cap_two u).bound b (by simpa using ok : Count.Check 1 t (Fintype.card (Fin k)) m)
  exact z.not_ge (p.trans_eq e.symm)

#print axioms quarter
#print axioms necessary
#print axioms lower_by_check
end Bounds766.Powers
