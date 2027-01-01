import ErdosGraph3.TreePriceUnrestricted

/-!
# A strict separation at the random-colouring scale for Erdős 564

On the same cube of height floor(k²/6), unrestricted two-colourings
can avoid a monochromatic k-set, while every colouring determined
by the two branching nodes forces one. This comparison concerns a
restricted method of constructing lower bounds.
-/

noncomputable section
namespace Bounds564.Profile
open Real Filter Topology
open scoped Classical

open Bounds86 Bounds562 Finset
variable {m k : ℕ}

def Separate (m k : ℕ) :=
  (∃ c : Finset (Cube.Word m) → Bool, ¬Has c univ k) ∧
    ∀ c : Finset (Cube.Word m) → Bool, Cube.LocalRule c → Has c univ k

theorem separate_range {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, ε*(k:ℝ)^2 ≤ m → (m:ℝ) ≤ (k:ℝ)^2/6 → Separate m k := by
  filter_upwards [unrestricted,subquadratic p] with k v g
  intro m l u
  exact ⟨v m u,fun c i => g m l i.tree⟩

theorem separate : ∀ᶠ k : ℕ in atTop, Separate ⌊(k:ℝ)^2/6⌋₊ k := by
  filter_upwards [separate_range (by norm_num : (0:ℝ) < 1/7),
    eventually_ge_atTop (7:ℕ)] with k g h
  have v : (7:ℝ) ≤ k := by exact_mod_cast h
  refine g _ ?_ (Nat.floor_le (by positivity))
  linarith only [Nat.lt_floor_add_one ((k:ℝ)^2/6),pow_le_pow_left₀ (by norm_num) v 2]

theorem ordered_separation :
    ∀ᶠ k : ℕ in atTop, let m := ⌊(k:ℝ)^2/6⌋₊
      (∃ c : Finset (Cube.Word m) → Bool, ¬Has c univ k) ∧
      ∀ c : Finset (Cube.Word m) → Bool, ∀ g : ℕ → ℕ → Bool, Cube.OrderedRule c g →
        ∃ X, #X = k ∧ ∃ z, MonoOn 3 c X z := by
  filter_upwards [separate] with k h
  refine ⟨h.1,?_⟩
  intro c g t
  obtain ⟨X,_,u,v⟩ := h.2 c t.local_rule
  exact ⟨X,u,v⟩

#print axioms separate_range
#print axioms separate
#print axioms ordered_separation
end Bounds564.Profile
