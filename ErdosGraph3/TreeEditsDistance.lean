import ErdosGraph3.TreeEditsBlock

/-!
# A near-cubic edit lower bound on arbitrary induced sets

Compare a colouring defined by branching nodes to an arbitrary
second colouring avoiding monochromatic k-sets. Their disagreements
must block every monochromatic (k+1)-set of the first colouring.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

def changes (T : Finset V) (c d : Finset V → Bool) :=
  (T.powersetCard 3).filter (fun E => c E ≠ d E)

omit [DecidableEq V] in
lemma forced (v : ¬Has d T k) : Block c T (k+1) 3 (changes T c d) := by
  refine ⟨filter_subset _ _,?_⟩
  rintro X i j ⟨z,g⟩
  by_contra! a
  obtain ⟨Y,p,q⟩ := exists_subset_card_eq (show k ≤ #X by omega)
  apply v
  refine ⟨Y,p.trans i,q,z,?_⟩
  intro E l h
  have b : E ⊆ X := l.trans p
  by_contra w
  exact a E (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨b.trans i,h⟩,
    fun e => w (e.symm.trans (g E b h))⟩) b

theorem far (a : 0 < α) (b : 0 < β) (u : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S T : Finset V}, Tree e c n S → T ⊆ S → exp (β*n) ≤ #T →
          ∀ d, ¬Has d T k → (#T:ℝ)^(3-ε) ≤ #(changes T c d) := by
  filter_upwards [blocking a b u] with k w
  exact fun n i _ _ _ _ _ _ _ g j l _ v => w n i g j l (forced v)

lemma card_depth (g : Tree e c n S) : exp (log 2*n) ≤ #S := by
  rw [mul_comm,exp_nat_mul,exp_log (by norm_num),g.size]
  push_cast
  exact le_rfl

theorem distance (a : 0 < α) (u : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ c d : Finset (Cube.Word n) → Bool, Cube.LocalRule c → ¬Has d univ k →
        ((2:ℝ)^n)^(3-ε) ≤ #(changes univ c d) := by
  filter_upwards [far a (log_pos (by norm_num : (1:ℝ) < 2)) u] with k w
  intro n i c d g v
  have h := w n i g.tree Subset.rfl (card_depth g.tree) d v
  rw [g.tree.size] at h
  push_cast at h
  exact h

#print axioms forced
#print axioms far
#print axioms distance
end Bounds564.Edits
