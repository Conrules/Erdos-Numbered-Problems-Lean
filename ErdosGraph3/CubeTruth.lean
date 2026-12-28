import ErdosGraph3.CubePatternLimit

/-!
# Truth table representations and a size obstruction

Every graph gives a finite XOR formula for its directional
indicators. Take one complete pattern for every retained edge.
Consequently the lower bound on all formula sizes below has
content for every graph. An efficient representation would need
to compress the table by grouping inputs or allowing cancellation.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph Filter
variable {n : ℕ}

def truthTable (H : Graph n) : Formula (Fin n) where
  terms i := ((((univ : Finset (Fin n)).erase i).powerset).filter
    (fun s => edgeRule H i s = 1)).image (fun s => (univ.erase i,s))
  off i p hp := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hp
    exact notMem_erase _ _

theorem pattern_whole {s : Finset (Fin n)} (i : Fin n) (hs : s ⊆ univ.erase i)
    (x : Finset (Fin n)) : agrees (univ.erase i) s x ↔ x.erase i = s := by
  constructor
  · intro h
    ext j
    by_cases t : j = i
    · subst j
      have e : i ∉ s := fun b => notMem_erase _ _ (hs b)
      simp [e]
    · simpa [t] using h j (by simp [t])
  · rintro rfl j hj
    simp [(mem_erase.mp hj).1]

theorem truthTable_rule (H : Graph n) : (truthTable H).rule = edgeRule H := by
  funext i x
  have h : edgeRule H i (x.erase i) = edgeRule H i x := by
    by_cases e : i ∈ x
    · have v := edge_blind H i (mem_univ i) (x.erase i)
      rwa [insert_erase e,eq_comm] at v
    · rw [erase_eq_of_notMem e]
  let D := ((univ.erase i).powerset).filter (fun s => edgeRule H i s = 1)
  have e (s : Finset (Fin n)) (hs : s ∈ D) :
      conjunction (univ.erase i) s x = if x.erase i = s then 1 else 0 := by
    rw [conjunction,propext (pattern_whole i (mem_powerset.mp (mem_filter.mp hs).1) x)]
    by_cases u : x.erase i = s <;> simp [u]
  unfold Formula.rule
  dsimp only [truthTable]
  rw [sum_image (by intro a _ b _ h; exact (Prod.mk.inj h).2)]
  change (∑ s ∈ D, conjunction (univ.erase i) s x) = _
  rw [sum_congr rfl e,sum_ite_eq]
  have b : x.erase i ⊆ univ.erase i := fun j hj =>
    mem_erase.mpr ⟨(mem_erase.mp hj).1,mem_univ j⟩
  simp only [D,mem_filter,mem_powerset,b,true_and,h]
  unfold edgeRule
  split <;> simp

theorem formula_size_obstruction (d : ℕ) (A : ℝ) (ha : 0 ≤ A)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n → Bool),
      H ≤ cube n → ¬ cycleGraph 4 ⊑ H →
      (1 / 2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ) →
      ∀ T : Formula (Fin n), edgeRule H = T.rule → A * (n : ℝ)^(d+1) < T.size := by
  filter_upwards [erdos_86_polynomial_size d A ha ε he] with n b H h q e T t
  exact lt_of_not_ge fun u => q (b H h ⟨T,t,u⟩ e)

#print axioms truthTable_rule
#print axioms formula_size_obstruction
end Bounds86
