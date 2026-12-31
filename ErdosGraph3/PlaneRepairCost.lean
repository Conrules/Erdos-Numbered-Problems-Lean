import ErdosGraph3.PlaneRepairIterate

/-!
# An explicit cost for covering the missed blocks

In particular at most n missed blocks can be repaired
with at most 1 + (exp(r)+2 log n)/r additional points on
any block, for each r > 0.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {P L : Type} {A : L → Finset P} {i j : L} {S T : Finset P}
  {U : Finset L} {m n k d q : ℕ} {r x y z : ℝ}

variable [Fintype L]

theorem Family.cost (h : Family A n) (U : Finset L) (p : 0 < r) :
    ∃ S : Finset P, (∀ i ∈ U, 1 ≤ hits A S i) ∧
      Bounded A S (1+(U.card*(exp r/n)+2*log n)/r) := by
  obtain ⟨S,f,c,w⟩ := h.representatives U r
  refine ⟨S,c.1,?_⟩
  intro i
  have g := charged_bound w h.pos i
  have l := (le_div_iff₀ p).mpr ((mul_comm _ _).trans_le g)
  have b : (hits A S i:ℝ) ≤ (f i:ℝ)+1 := by exact_mod_cast charge c i
  linarith

theorem Family.repair (h : Family A n) (b : Bounded A S x) (p : 0 < r) :
    ∃ T : Finset P, S ⊆ T ∧
      Meets A T (x+(1+((missed A S).card*(exp r/n)+2*log n)/r)) := by
  obtain ⟨V,g,e⟩ := h.cost (missed A S) p
  exact ⟨S ∪ V,subset_union_left,fill b e g⟩

theorem Family.few (h : Family A n) (b : Bounded A S x)
    (u : (missed A S).card ≤ n) (p : 0 < r) :
    ∃ T : Finset P, S ⊆ T ∧ Meets A T (x+(1+(exp r+2*log n)/r)) := by
  obtain ⟨T,e,g⟩ := h.repair b p
  have v : 0 < (n:ℝ) := by exact_mod_cast h.pos
  have i := mul_le_mul_of_nonneg_right
    (show ((missed A S).card:ℝ) ≤ n by exact_mod_cast u)
    (by positivity : 0 ≤ exp r/n)
  rw [mul_div_cancel₀ _ v.ne'] at i
  exact ⟨T,e,g.weaken (by gcongr)⟩
#print axioms Family.cost
#print axioms Family.repair
#print axioms Family.few
end Bounds1159
