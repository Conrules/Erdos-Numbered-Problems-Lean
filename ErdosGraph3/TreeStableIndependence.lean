import ErdosGraph3.TreeStablePacks

/-!
# Size of induced exceptions versus total edit budget

If fewer than N^ρ triples can be changed, every subset with no
monochromatic k-set has size below N^γ for every fixed γ > ρ/3,
assuming γ is positive. This bound is uniform over all edits and
all choices of the exceptional set.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

variable {j : ℕ}

variable {η : ℝ}

variable {γ ρ : ℝ}

omit [DecidableEq V] in
lemma local_edits (i : U ⊆ T) : changes U c d ⊆ changes T c d := by
  intro E m
  obtain ⟨g,h⟩ := mem_filter.mp m
  obtain ⟨l,q⟩ := mem_powersetCard.mp g
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨l.trans i,q⟩,h⟩

lemma allowance (g : 0 < γ) (y : ρ < 3*γ) :
    ∃ ε : ℝ, 0 < ε ∧ 0 ≤ 3-ε ∧ ρ ≤ γ*(3-ε) := by
  let ε := min 1 ((3*γ-ρ)/γ)
  have u : 0 < ε := lt_min one_pos (div_pos (by linarith) g)
  have i : ε ≤ 1 := min_le_left _ _
  have j : ε ≤ (3*γ-ρ)/γ := min_le_right _ _
  rw [le_div_iff₀ g] at j
  exact ⟨ε,u,by linarith,by linarith⟩

theorem exceptional (a : 0 < α) (b : 0 < β) (g : 0 < γ) (y : ρ < 3*γ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S T : Finset V}, Tree e c n S → T ⊆ S → exp (β*n) ≤ #T →
          ∀ {d}, (#(changes T c d):ℝ) < (#T:ℝ)^ρ →
            ∀ U ⊆ T, ¬Has d U k → (#U:ℝ) < (#T:ℝ)^γ := by
  obtain ⟨ε,u,x,j⟩ := allowance g y
  filter_upwards [far a (mul_pos b g) u] with k w
  intro n h V I q e c S T v t f d i U l z
  by_contra! m
  have p : (1:ℝ) ≤ #T := (one_le_exp (by positivity)).trans f
  have s : exp (β*γ*n) ≤ #U := calc
    _ = (exp (β*n))^γ := by rw [←exp_mul]; ring_nf
    _ ≤ _ := (rpow_le_rpow (exp_pos _).le f g.le).trans m
  apply i.not_ge
  calc
    _ ≤ (#T:ℝ)^(γ*(3-ε)) := rpow_le_rpow_of_exponent_le p j
    _ = ((#T:ℝ)^γ)^(3-ε) := rpow_mul (by positivity) _ _
    _ ≤ (#U:ℝ)^(3-ε) := rpow_le_rpow (by positivity) m x
    _ ≤ (#(changes U c d):ℝ) := w n h v (l.trans t) s d z
    _ ≤ _ := Nat.cast_le.mpr (card_le_card (local_edits l))

#print axioms local_edits
#print axioms exceptional
end Bounds564.Edits
