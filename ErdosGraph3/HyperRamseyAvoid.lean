import ErdosGraph3.HyperRamseyLocal

/-!
# A finite lower bound for every uniformity

At zero entropy loss, the colouring criterion produces both
colours on every k-set. Substitute the forcing order itself to
obtain a strict lower bound without a rounding step.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Bounds563.Entropy RamseyGaps.Local

variable {V : Type} {P Q E : Finset V} {S T : Finset (Finset V)}
  {r k m n b : ℕ} {α : ℝ}

theorem below (P : Finset V) (c : Finset V → Bool)
    (h : ∀ Q ⊆ P, #Q = k → ∀ z, 0 < share r c z Q) : #P < R r k := by
  by_contra! g
  obtain ⟨Q,i,j,z,v⟩ := extract P g c
  obtain ⟨E,e⟩ := card_pos.mp (h Q i j (!z))
  obtain ⟨u,y⟩ := mem_filter.mp e
  obtain ⟨l,a⟩ := mem_powersetCard.mp u
  exact (by cases z <;> decide : z ≠ !z) ((v E l a).symm.trans y)

theorem spencer (k2 : 2 ≤ k.choose r)
    (h : exp 1*(k.choose r:ℝ)*((n-r).choose (k-r):ℝ) ≤ 2^(k.choose r - 1)) :
    n < R r k := by
  let P : Finset (Fin n) := univ
  have e : #P = n := by simp [P]
  have j : 2*exp 1*(k.choose r:ℝ)*((#P-r).choose (k-r):ℝ) ≤ exp (k.choose r * rate 0) := by
    rw [e,rate,binEntropy_zero,sub_zero,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    have g := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k.choose r)] at g
    linarith only [g]
  obtain ⟨c,w⟩ := local_coloring P le_rfl (by norm_num) k2 j
  rw [←e]
  apply below P c
  intro Q i l z
  simpa using w Q i l z

theorem forced_incidence (k2 : 2 ≤ k.choose r) :
    (2:ℝ)^(k.choose r-1) <
      exp 1*(k.choose r:ℝ)*((R r k-r).choose (k-r):ℝ) :=
  lt_of_not_ge (fun h => (Nat.lt_irrefl _) (spencer k2 h))

#print axioms below
#print axioms spencer
#print axioms forced_incidence
end Bounds562
