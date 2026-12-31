import ErdosGraph3.EvenScalePowers
import ErdosGraph3.EvenCircuitCount
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Matching the exponent in Erdős problem 572

Goal uses the extremal number and the real exponent of
Formal Conjectures. Growth records a quantitative version.
-/

noncomputable section
namespace Bounds572
open Filter Real
open scoped Classical

open scoped Topology
variable {p q k m n a b : ℕ} {c x y : ℝ}

lemma field_of_size (h : IsPrimePow q) :
    ∃ F : Type, ∃ _ : Field F, ∃ inst : Fintype F, @Fintype.card F inst = q := by
  obtain ⟨p,m,w,b,z⟩ := (isPrimePow_nat_iff q).mp h
  let : Fact p.Prime := ⟨w⟩
  let F := GaloisField p m
  let : Fintype F := Fintype.ofFinite _
  exact ⟨F,inferInstance,inferInstance,by
    rw [Fintype.card_eq_nat_card,GaloisField.card p m b.ne',z]⟩

def Goal (k : ℕ) := ∃ c > (0:ℝ), ∀ᶠ n : ℕ in atTop,
  c*(n:ℝ)^(1+1/(k:ℝ)) ≤ (SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2*k)):ℝ)

def Growth (k a b : ℕ) := ∀ ⦃c : ℝ⦄, c < factor a b k (k+1) →
  ∀ᶠ n : ℕ in atTop, c*(n:ℝ)^(1+1/(k:ℝ)) ≤ (ex n k:ℝ)

theorem Growth.goal (u : 0 < a) (v : 0 < b) (g : Growth k a b) : Goal k := by
  obtain ⟨c,s,t⟩ := exists_between (factor_pos u v k (k+1))
  exact ⟨c,s,g t⟩

theorem growth (u : 0 < a) (v : 0 < k)
    (d : ∀ q : ℕ, IsPrimePow q → ∀ n, a*q^k ≤ n → b*q^(k+1) ≤ ex n k) :
    Growth k a b := by
  intro c h
  have w := powers (G := fun n => ex n k) u v
    (fun p i => d p ((isPrimePow_nat_iff p).mpr ⟨p,1,i,by decide,pow_one p⟩)) h
  rwa [show (↑(k+1:ℕ):ℝ)/k = 1+1/(k:ℝ) by push_cast;field_simp] at w

#print axioms field_of_size
#print axioms Growth.goal
#print axioms growth
end Bounds572
