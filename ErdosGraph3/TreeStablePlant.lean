import ErdosGraph3.TreeStableIndependence

/-!
# Planting an exceptional set with the matching exponent

In the presence of any k-avoiding colouring, the restriction to
a prescribed U can be copied at a cost of at most choose(|U|,3)
edits, leaving every other triple unchanged.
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

def plant (c d : Finset V → Bool) (U : Finset V) (E : Finset V) :=
  if E ⊆ U then d E else c E

lemma plant_free (w : ¬Has d T k) (l : U ⊆ T) : ¬Has (plant c d U) U k := by
  rintro ⟨X,i,j,z,v⟩
  apply w
  refine ⟨X,i.trans l,j,z,?_⟩
  intro E h a
  simpa [plant,h.trans i] using v E h a

lemma only_inside (c d : Finset V → Bool) (U T : Finset V) :
    changes T c (plant c d U) ⊆ U.powersetCard 3 := by
  intro E a
  obtain ⟨i,j⟩ := mem_filter.mp a
  refine mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp i).2⟩
  by_contra q
  exact j (by simp [plant,q])

lemma planting_cost (p : 0 < #T) (b : (#U:ℝ) ≤ (#T:ℝ)^γ) :
    (#(changes T c (plant c d U)):ℝ) < (#T:ℝ)^(3*γ) := by
  have s := card_le_card (only_inside c d U T)
  rw [card_powersetCard] at s
  rcases U.eq_empty_or_nonempty with a|a
  · subst U
    rw [card_empty,Nat.choose_zero_succ] at s
    exact lt_of_le_of_lt (Nat.cast_le.mpr s) (by push_cast; positivity)
  calc
    _ < (#U:ℝ)^3 := by
      exact_mod_cast lt_of_le_of_lt s (Nat.choose_lt_pow (card_pos.mpr a).ne' (by decide : 2 ≤ 3))
    _ ≤ ((#T:ℝ)^γ)^3 := pow_le_pow_left₀ (by positivity) b _
    _ = _ := by rw [←rpow_mul_natCast (by positivity)]; push_cast; rw [mul_comm γ]

theorem any_exception (w : ¬Has d T k) (c : Finset V → Bool) (p : 0 < #T)
    (v : γ ≤ 1) :
    ∃ U ⊆ T, #U = ⌊(#T:ℝ)^γ⌋₊ ∧ ¬Has (plant c d U) U k ∧
      (#(changes T c (plant c d U)):ℝ) < (#T:ℝ)^(3*γ) := by
  have i := Nat.floor_le (show 0 ≤ (#T:ℝ)^γ by positivity)
  have l := rpow_le_rpow_of_exponent_le (by exact_mod_cast p : (1:ℝ) ≤ #T) v
  rw [rpow_one] at l
  obtain ⟨U,u,g⟩ := exists_subset_card_eq (Nat.cast_le.mp (i.trans l))
  refine ⟨U,u,g,plant_free w u,planting_cost p ?_⟩
  rwa [g]

#print axioms plant_free
#print axioms only_inside
#print axioms planting_cost
#print axioms any_exception
end Bounds564.Edits
