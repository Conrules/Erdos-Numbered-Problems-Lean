import ErdosGraph3.SkewBalanceDeletion

/-!
# Testing only one cardinality

The strict density test on the m-subsets implies the same strict
test on all larger subsets, for the graph and for its complement.
-/

noncomputable section
namespace Bounds563.Balance
open Finset SimpleGraph Real Bounds563.Entropy RamseyGaps.Local
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {B S X Y E : Finset V} {T : Finset (Finset V)}
  {x y : V} {m n k b d : ℕ} {α p q c : ℝ}

theorem extend (k : 2 ≤ m)
    (h : ∀ X : Finset V, #X = m → α * (#X:ℝ) * (#X-1) < mass G X)
    (S : Finset V) (v : m ≤ #S) : α * (#S:ℝ) * (#S-1) < mass G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases v.eq_or_lt with f|f
    · exact h S f.symm
    have p : 2 < (#S:ℝ) := by exact_mod_cast k.trans_lt f
    have w (x : V) (i : x ∈ S) :
        α * ((#S:ℝ)-1) * (#S-2) < mass G (S.erase x) := by
      have r := card_erase_add_one i
      have j := ih _ (erase_ssubset i) (by omega)
      have e : (#(S.erase x):ℝ)+1 = #S := by exact_mod_cast r
      rw [←e]
      convert! j using 1
      ring
    have r := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < #S)) w
    rw [sum_const,nsmul_eq_mul,deletion_sum] at r
    apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr p.le)
    linarith only [r]

theorem exact_size (k : 2 ≤ m) :
    balanced G m α ↔ ∀ X : Finset V, #X = m →
      α * (#X:ℝ) * (#X-1) < mass G X ∧ α * (#X:ℝ) * (#X-1) < mass Gᶜ X := by
  refine ⟨fun h X e => h X e.ge,fun g X e => ?_⟩
  exact ⟨extend k (fun Y i => (g Y i).1) X e,extend k (fun Y i => (g Y i).2) X e⟩
#print axioms extend
#print axioms exact_size
end Bounds563.Balance
