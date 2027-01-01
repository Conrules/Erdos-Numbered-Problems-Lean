import ErdosGraph3.TreeEditsArity

/-!
# Many triples are needed to hit all monochromatic sets

This is a hereditary statement, with the power measured in the
number of retained leaves. The marked triples may be chosen
adaptively after the entire colouring is known.
-/

noncomputable section
namespace Bounds564.Edits
open Finset Real Filter Profile Bounds86
open scoped Classical

variable {V : Type} [DecidableEq V] {S T U E X Y : Finset V}
  {F G : Finset (Finset V)} {n m s r t k : ℕ} {c d : Finset V → Bool}

variable {I : Type} {e : V → V → I} {α β δ ε x y : ℝ}

def Block (c : Finset V → Bool) (T : Finset V) (k r : ℕ) (F : Finset (Finset V)) :=
  F ⊆ T.powersetCard r ∧
    ∀ X ⊆ T, #X = k → (∃ z, MonoOn 3 c X z) → ∃ E ∈ F, E ⊆ X

omit [DecidableEq V] in
lemma Block.marks (w : Block c T k r F)
    (q : ∀ U ⊆ T, ¬Has c U k → log #U < x) :
    Marks T F ⌊exp x⌋₊ := by
  intro U i j
  apply Nat.le_floor
  rcases U.eq_empty_or_nonempty with a|a
  · simpa [a] using (exp_pos x).le
  rw [←log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr a))]
  apply le_of_lt
  apply q U i
  rintro ⟨X,h,v,f⟩
  obtain ⟨E,m,s⟩ := w.2 X (h.trans i) v f
  exact j E m (s.trans h)

theorem blocking (a : 0 < α) (b : 0 < β) (u : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S T : Finset V}, Tree e c n S → T ⊆ S → exp (β*n) ≤ #T →
          ∀ {F}, Block c T (k+1) 3 F → (#T:ℝ)^(3-ε) ≤ #F := by
  obtain ⟨δ,d,w⟩ := at_scale a b u
  filter_upwards [w,sparse_bound a d] with k l g
  intro n h V I q e c S T v t f F j
  obtain ⟨p,i,r,s⟩ := l n h #T f
  exact exponent (j.marks (fun U y => g n h v (y.trans t))) j.1 p i r s

theorem all_blockers (a : 0 < α) (b : 0 < β) (u : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S T : Finset V}, Tree e c n S → T ⊆ S → exp (β*n) ≤ #T →
          ∀ {r F}, 0 < r → Block c T (k+1) r F → ((#T:ℝ)^(1-ε))^r ≤ #F := by
  obtain ⟨δ,d,w⟩ := at_scale a b u
  filter_upwards [w,sparse_bound a d] with k l g
  intro n h V I q e c S T v t f r F z j
  obtain ⟨p,i,y,s⟩ := l n h #T f
  exact high_power (j.marks (fun U b' => g n h v (b'.trans t))) j.1 z p i y s

#print axioms all_blockers
#print axioms Block.marks
#print axioms blocking
end Bounds564.Edits
