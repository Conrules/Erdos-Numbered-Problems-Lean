import ErdosGraph3.CubePolynomial
import ErdosGraph3.CubeMean

/-!
# Signed conjunctions and their exact probabilities

A pattern prescribes either zero or one on each bit of a finite
support. Requiring agreement on a bits costs precisely 2⁻ᵃ in
uniform measure, including the empty pattern.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V]

def agrees (S t x : Finset V) := ∀ i ∈ S, i ∈ x ↔ i ∈ t

theorem agrees_insert (S t x : Finset V) (i : V) :
    agrees (insert i S) t x ↔ (i ∈ x ↔ i ∈ t) ∧ agrees S t x := by
  simp [agrees]

theorem agrees_toggle {S : Finset V} {i : V} (h : i ∉ S) (t x : Finset V) :
    agrees S t (toggle i x) ↔ agrees S t x := by
  have u (a : V) (ha : a ∈ S) : a ≠ i := by rintro rfl; contradiction
  exact ⟨fun b a ha => (toggle_other (u a ha)).symm.trans (b a ha),
    fun b a ha => (toggle_other (u a ha)).trans (b a ha)⟩

theorem pattern_pair {S : Finset V} {i : V} (h : i ∉ S) (t x : Finset V) :
    ind (agrees (insert i S) t x) + ind (agrees (insert i S) t (toggle i x)) =
      ind (agrees S t x) := by
  rw [agrees_insert,agrees_insert,agrees_toggle h]
  by_cases u : i ∈ x <;> by_cases v : i ∈ t <;> simp [ind,toggle,u,v]

variable [Fintype V]

theorem pattern_prob (S t : Finset V) :
    (2 : ℝ)^S.card * (uniform V).E (fun x => ind (agrees S t x)) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [ind,agrees,(uniform V).const]
  | @insert i S h ih =>
    have e := (uniform V).congr (pattern_pair h t)
    rw [(uniform V).add,mean_toggle i (fun x => ind (agrees (insert i S) t x)),
      ← two_mul] at e
    rw [card_insert_of_notMem h,pow_succ,mul_assoc,e,ih]

theorem pattern_mass (S t : Finset V) :
    (uniform V).E (fun x => ind (agrees S t x)) = ((2 : ℝ)^S.card)⁻¹ := by
  apply (mul_right_injective₀ (show (2 : ℝ)^S.card ≠ 0 by positivity))
  dsimp only
  rw [pattern_prob,mul_inv_cancel₀ (by positivity)]

#print axioms pattern_prob
#print axioms pattern_mass
end Bounds86
