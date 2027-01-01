import ErdosGraph3.TreeStablePlant

/-!
# Sharp exponent for exceptions and a near-cover by disjoint copies

On the N-point cube of depth floor(k²/6), an edit budget strictly
below N^(3γ) allows an exceptional set of size floor(N^γ), but
none of size N^(γ+ε) for any fixed ε positive and k large enough.
For a general large induced set, a maximal disjoint packing leaves
only an exceptional set.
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

theorem near_cover (a : 0 < α) (b : 0 < β) (g : 0 < γ) (y : ρ < 3*γ) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, α*(k:ℝ)^2 ≤ n →
      ∀ {V I : Type} [DecidableEq V] {e : V → V → I} {c : Finset V → Bool}
        {S T : Finset V}, Tree e c n S → T ⊆ S → exp (β*n) ≤ #T →
          ∀ {d}, (#(changes T c d):ℝ) < (#T:ℝ)^ρ →
            ∃ G, Pack d T k 1 G ∧ (#(T \ G.biUnion id):ℝ) < (#T:ℝ)^γ := by
  filter_upwards [exceptional a b g y,eventually_ge_atTop (1:ℕ)] with k w p
  intro n h V I q e c S T v t f d i
  obtain ⟨G,j,l⟩ := pack_block d T p
  exact ⟨G,j,w n h v t f i _ sdiff_subset (leftover l)⟩

def Sharp (c : Finset V → Bool) (T : Finset V) (k : ℕ) (γ ε : ℝ) :=
  (∃ d, (#(changes T c d):ℝ) < (#T:ℝ)^(3*γ) ∧
    ∃ U ⊆ T, #U = ⌊(#T:ℝ)^γ⌋₊ ∧ ¬Has d U k) ∧
  ∀ d, (#(changes T c d):ℝ) < (#T:ℝ)^(3*γ) →
    ∀ U ⊆ T, ¬Has d U k → (#U:ℝ) < (#T:ℝ)^(γ+ε)

theorem sharp (g : 0 ≤ γ) (v : γ ≤ 1) (u : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, let n := ⌊(k:ℝ)^2/6⌋₊
      ∀ c : Finset (Cube.Word n) → Bool, Cube.LocalRule c → Sharp c univ k γ ε := by
  have a : (0:ℝ) < 1/7 := by norm_num
  have b := log_pos (by norm_num : (1:ℝ) < 2)
  have x : 3*γ < 3*(γ+ε) := by linarith
  filter_upwards [separate,exceptional a b (by positivity) x,
    eventually_ge_atTop (7:ℕ)] with k z w j
  intro n c i
  have r : (7:ℝ) ≤ k := by exact_mod_cast j
  have l : 1/7*(k:ℝ)^2 ≤ (n:ℝ) := by
    dsimp [n]
    linarith only [Nat.lt_floor_add_one ((k:ℝ)^2/6),pow_le_pow_left₀ (by norm_num) r 2]
  obtain ⟨d,f⟩ := z.1
  have p : 0 < #(univ : Finset (Cube.Word n)) := by rw [i.tree.size]; positivity
  obtain ⟨U,m,t,y,o⟩ := any_exception f c p v
  exact ⟨⟨plant c d U,o,U,m,t,y⟩,fun _ => w n l i.tree Subset.rfl (card_depth i.tree)⟩

#print axioms near_cover
#print axioms sharp
end Bounds564.Edits
