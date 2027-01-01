import ErdosGraph3.TreeStableMixed

/-!
# Dichotomy between edits and blockers after recolouring

If a set supports a monochromatic copy in the original colouring,
it either meets the edits or supports that same copy after editing.
We count edits and blockers with their own uniformities.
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

lemma substitute (v : Block d T k r F)
    (q : ∀ U ⊆ T, ¬Has c U k → log #U < x) :
    Marks T (changes T c d ∪ F) ⌊exp x⌋₊ := by
  intro U i j
  apply Nat.le_floor
  rcases U.eq_empty_or_nonempty with a|a
  · simpa [a] using (exp_pos x).le
  rw [←log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr a))]
  apply le_of_lt
  apply q U i
  rintro ⟨X,h,w,z,f⟩
  have l : MonoOn 3 d X z := by
    intro E b t
    by_contra u
    apply j E _ (b.trans h)
    apply mem_union_left
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(b.trans h).trans i,t⟩,
      fun e => u (e.symm.trans (f E b t))⟩
  obtain ⟨E,m,s⟩ := v.2 X (h.trans i) w ⟨z,l⟩
  exact j E (mem_union_right _ m) (s.trans h)

theorem robust_blockers (a : 0 < α) (b : 0 < β) (u : 0 < ε) (y : 0 < η) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S T : Finset V}, Tree e c n S → T ⊆ S → exp (β*n) ≤ #T →
          ∀ {d}, (#(changes T c d):ℝ) < (#T:ℝ)^(3-η) →
            ∀ {r F}, 0 < r → Block d T (k+1) r F → ((#T:ℝ)^(1-ε))^r ≤ #F := by
  let μ := min (η/3) ε
  have z : 0 < μ := lt_min (by positivity) u
  obtain ⟨δ,h,w⟩ := at_scale a b z
  filter_upwards [w,sparse_bound a h] with k l g
  intro n p V I q e c S T v t f d i r F j o
  obtain ⟨s,x₁,x₂,x₃⟩ := l n p #T f
  have m : (1:ℝ) ≤ #T := by exact_mod_cast s
  have R := substitute (c := c) o (fun U y' => g n p v (y'.trans t))
  have L := dichotomy (show changes T c d ⊆ T.powersetCard 3 from filter_subset _ _)
    o.1 (by decide) j R s x₁ x₂ x₃
  rcases L with le|ge
  · have a' : 3-η ≤ (1-μ)*(3:ℕ) := by
      push_cast
      linarith only [show μ ≤ η/3 from min_le_left _ _]
    rw [←rpow_mul_natCast (by positivity)] at le
    exact (i.not_ge ((rpow_le_rpow_of_exponent_le m a').trans le)).elim
  exact (pow_le_pow_left₀ (by positivity)
    (rpow_le_rpow_of_exponent_le m (sub_le_sub_left (min_le_right _ _) 1)) r).trans ge

#print axioms substitute
#print axioms robust_blockers
end Bounds564.Edits
