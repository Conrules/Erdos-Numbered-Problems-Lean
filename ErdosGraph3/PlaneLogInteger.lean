import ErdosGraph3.PlaneLogOrder

/-!
# The strict integer parameter in the literature

One integer k works for all planes of each sufficiently large
order q. Both inequalities k < c log q and |S ∩ l| < k are
strict, as in the original property B(k) convention.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

variable {n d q : ℕ} {a b c p t u v r x y z : ℝ}

open Configuration
open Configuration.ProjectivePlane

theorem integer_bound (w : exp 1 < c) :
    ∀ᶠ q : ℕ in atTop, ∃ k : ℕ, (k:ℝ) < c*log q ∧
      ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ _ : ProjectivePlane P L, order P L = q →
      ∃ S : Set P, ∀ l : L,
        1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧
        (S ∩ {p : P | p ∈ l}).ncard < k := by
  obtain ⟨x,e,g⟩ := exists_between w
  filter_upwards [erdos_1159_log e,scale 2 (sub_pos.mpr g),
    eventually_ge_atTop (1:ℕ)] with q b l a
  have s : 0 ≤ x*log q :=
    mul_nonneg ((exp_pos 1).trans e).le (log_nonneg (by exact_mod_cast a))
  refine ⟨⌊x*log q⌋₊+1,?_,?_⟩
  · rw [Nat.cast_succ]
    linarith only [Nat.floor_le s,l]
  intro P L i f t r y
  obtain ⟨S,h⟩ := b P L i f t r y
  exact ⟨S,fun j => ⟨(h j).1,Nat.lt_succ_of_le (Nat.le_floor (h j).2)⟩⟩
#print axioms integer_bound
end Bounds1159
