import ErdosGraph3.CubeFibresOrders
import ErdosGraph3.SevenRowsTransfer

/-!
# Padding the construction and choosing a comparison ratio

Since the cube has no isolated vertices, adding isolated
vertices to a cube-free graph preserves the condition.
An order between r² n and n pays a factor r³ in the
leading coefficient.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

open Real
variable {p n m : ℕ} {c : ℝ}

lemma active (a : Fin 3 → Bool) : ∃ b, Q3.Adj a b := by
  let b := Function.update a 0 (!a 0)
  have u : (univ.filter (fun i => a i ≠ b i)) = {0} := by
    ext i
    by_cases e : i = 0
    · subst i
      cases h : a 0 <;> simp [b,h]
    simp [b,e]
  exact ⟨b,(congrArg Finset.card u).trans (card_singleton _)⟩

theorem pad (v : m ≤ n) : extremalNumber m Q3 ≤ extremalNumber n Q3 := by
  rw [← Fintype.card_fin m,extremalNumber_le_iff]
  intro G d no
  let i := Fin.castLEEmb v
  have t : Q3.Free (G.map i) := fun p => no (Bounds766.Seven.reflect_copy active i p)
  have b := card_edgeFinset_le_extremalNumber t
  rw [Fintype.card_fin,← Set.ncard_coe_finset,coe_edgeFinset,edgeSet_map,
    Set.ncard_image_of_injective _ i.sym2Map.injective] at b
  rwa [← Set.ncard_coe_finset,coe_edgeFinset]

lemma parameter (hc : c < lead) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ c < lead*r^3 := by
  have p := lead_pos
  have u : (2*lead+c)/(3*lead) < 1 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  obtain ⟨r,a,b⟩ := exists_between (max_lt (show (0:ℝ) < 1 by norm_num) u)
  obtain ⟨z,e⟩ := max_lt_iff.mp a
  rw [div_lt_iff₀ (by positivity)] at e
  refine ⟨r,z,b,?_⟩
  linarith only [e,mul_nonneg p.le (mul_nonneg (sq_nonneg (r-1)) (show 0 ≤ r+2 by positivity))]

lemma pay_loss (hp : p.Prime) (h : p % 8 = 3) (w : 7 ≤ p)
    (z : 3 ≤ nextTerm * p) :
    lead*sizeAt p*√(sizeAt p) ≤ extremalNumber (sizeAt p) Q3 := by
  have m : (p:ℝ)^4 ≤ sizeAt p := by exact_mod_cast order_low p
  have t := sqrt_le_sqrt (sqrt_le_sqrt m)
  rw [show (p:ℝ)^4 = ((p:ℝ)^2)^2 by ring,sqrt_sq (sq_nonneg _),sqrt_sq (by positivity)] at t
  have g := z.trans (mul_le_mul_of_nonneg_left t next_pos.le)
  linarith only [two_term hp h w,mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (sizeAt p))]

#print axioms active
#print axioms pad
#print axioms parameter
#print axioms pay_loss
end Bounds576
