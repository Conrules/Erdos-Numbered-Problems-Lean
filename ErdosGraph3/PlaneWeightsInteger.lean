import ErdosGraph3.PlaneWeightsOrder

/-!
# A common integer below e log q by an unbounded amount

Use the strict integer convention for the intersection cap.
For every fixed real c one may take k < e log q − c for
all sufficiently large q. The same k works for every plane
of that order.
-/

noncomputable section
namespace Bounds1159.Greedy
open Finset Filter Real
open scoped Classical

variable {α β t x y z : ℝ} {n k m d s H : ℕ} {f : ℕ → ℝ}

open Configuration
open Configuration.ProjectivePlane

theorem strict_cap (q : ℕ) (p : 2 ≤ q) :
    ∃ k : ℕ, (k:ℝ) < exp 1 * log q - log (log q)/2 + 17 ∧
      ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ _ : ProjectivePlane P L, order P L = q →
      ∃ S : Set P, ∀ l : L,
        1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧
        (S ∩ {p : P | p ∈ l}).ncard < k := by
  refine ⟨⌈target (q+1:ℝ)⌉₊+1,?_,?_⟩
  · have a : (2:ℝ) ≤ q := by exact_mod_cast p
    have h := Nat.ceil_lt_add_one (show 0 ≤ target (q+1:ℝ) by
      linarith only [target_ge (show (1:ℝ) ≤ q+1 by linarith)])
    rw [Nat.cast_succ]
    unfold target at h ⊢
    linarith only [h,target_order a]
  intro P L i f t r e
  subst q
  obtain ⟨S,g⟩ := integer_uniform _ P L _ (projective P L)
  refine ⟨S,fun l => ?_⟩
  rw [incidence]
  have b := g.2 l
  rw [Nat.cast_add,Nat.cast_one] at b
  exact ⟨g.1 l,Nat.lt_succ_of_le (Nat.cast_le.mp b)⟩

theorem below_e (c : ℝ) :
    ∀ᶠ q : ℕ in atTop, ∃ k : ℕ, (k:ℝ) < exp 1 * log q - c ∧
      ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ _ : ProjectivePlane P L, order P L = q →
      ∃ S : Set P, ∀ l : L,
        1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧
        (S ∩ {p : P | p ∈ l}).ncard < k := by
  have g : Tendsto (fun q : ℕ => log (log q)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 2,g.eventually (eventually_ge_atTop (2*c+34))]
    with q p t
  change 2*c+34 ≤ log (log q) at t
  obtain ⟨k,d,h⟩ := strict_cap q p
  exact ⟨k,by linarith only [d,t],h⟩
#print axioms strict_cap
#print axioms below_e
end Bounds1159.Greedy
