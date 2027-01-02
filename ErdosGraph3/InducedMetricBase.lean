import ErdosGraph3.InducedBoundaryFormula

/-!
# Arbitrary integer lengths on a finite family of pairs

We work with the lower bound on every nonempty even subfamily.
The lengths need not arise from the distinguished vertex in the contraction.
-/

noncomputable section
namespace Bounds614.Metric
open Finset SimpleGraph Real
open scoped Classical

open Bounds667 (edges pair_mem edge_rep edge_subset two)
open scoped symmDiff
variable {V : Type} {G : SimpleGraph V} {S A B C D T e f : Finset V}
  {E F H J K L P Q R : Finset (Finset V)} {x y z : V} {k n m d p q r t i j : ℕ}

open Cycles
variable {w : Finset V → ℕ}

/-- An integer cost on each unordered pair. -/
def mass (w : Finset V → ℕ) (F : Finset (Finset V)) := ∑ e ∈ F, w e

def Lower (w : Finset V → ℕ) (F : Finset (Finset V)) (k : ℕ) :=
  ∀ ⦃J⦄, Row F J → 2*k ≤ mass w J

lemma Lower.sub (l : Lower w F k) (i : E ⊆ F) : Lower w E k :=
  fun _ a => l (a.up i)

lemma mass_le (w : Finset V → ℕ) (i : E ⊆ F) : mass w E ≤ mass w F :=
  sum_le_sum_of_subset_of_nonneg i (fun _ _ _ => Nat.zero_le _)

def contribution (w : Finset V → ℕ) (J : Finset (Finset V)) (e : Finset V) : ℕ :=
  if e ∈ J then w e else 0

lemma terms (w : Finset V → ℕ) (i : J ⊆ H) :
    ∑ e ∈ H, contribution w J e = mass w J := by
  unfold contribution mass
  rw [←sum_filter,show H.filter (· ∈ J) = J by
    ext e
    exact mem_filter.trans (and_iff_right_of_imp (fun j => i j))]

lemma four_sets (w : Finset V → ℕ) (a : J ⊆ H) (b : K ⊆ H) (c : L ⊆ H)
    (h : ∀ e ∈ J, e ∈ K → e ∉ L) :
    mass w J + mass w K + mass w L + mass w (J ∆ K ∆ L) ≤ 2*mass w H := by
  rw [←terms w a,←terms w b,←terms w c,←terms w (xor_sub (xor_sub a b) c),
    ←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,mass,mul_sum]
  apply sum_le_sum
  intro e _
  specialize h e
  by_cases i : e ∈ J <;> by_cases j : e ∈ K <;> by_cases l : e ∈ L <;>
    simp [contribution,mem_symmDiff,i,j,l] at h ⊢ <;> omega

#print axioms mass_le
#print axioms four_sets
end Bounds614.Metric
