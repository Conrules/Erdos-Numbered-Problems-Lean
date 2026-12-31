import ErdosGraph3.ShadowEnergyRecord

/-!
# Accumulating the gains from disjoint corrections

After k steps we have either used at least rn columns
or at least kr|A| columns. In the first case the uniform
coefficient drops by r⁴.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

lemma Record.relax (q : Record G h κ r ρ L A C) (e : L ≤ ε) : Record G h κ r ρ ε A C := by
  obtain ⟨w,a,g⟩ := q
  exact ⟨w,fun D v p => (a D v p).trans (add_le_add le_rfl e),g⟩

theorem accumulate (u : Uniform G h κ ρ L) (l : 0 ≤ L)
    (b : System G B h κ) (p : 1 ≤ h) (a : 0 < r)
    (d : 2 ≤ r^2*mass A)
    (t : 4*(h:ℝ)*r*order V*mass A < ∑ x ∈ A, score G h κ (mean G A) x)
    (k : ℕ) :
    ∃ C, Record G h κ r ρ (2^k*L) A C ∧
      (r*order V ≤ mass C ∨ (k:ℝ)*r*mass A ≤ mass C) := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    exact ⟨∅,origin u,Or.inr (by simp [mass])⟩
  | succ k ih =>
    obtain ⟨C,q,w⟩ := ih
    rw [pow_succ',mul_assoc]
    by_cases e : r*order V ≤ mass C
    · exact ⟨C,q.relax (by linarith only [show 0 ≤ (2:ℝ)^k*L by positivity]),Or.inl e⟩
    have m := w.resolve_left e
    obtain ⟨D,z,f⟩ := q.grow b p a d t (le_of_not_ge e)
    exact ⟨D,z,Or.inr (by push_cast; linarith only [f,m])⟩

lemma Record.improve (q : Record G h κ r ρ L A C) (a : 0 < r)
    (c : r*order V ≤ mass C) (v : V → ℝ) :
    ∑ x ∈ A, score G h κ v x ≤ (ρ-r^4)*order V*mass A + L := by
  obtain ⟨w,b,g⟩ := q
  have t := b A (mean G A) (fun _ _ => rfl)
  rw [sum_add_distrib] at t
  have rc := mul_le_mul_of_nonneg_left c (mul_nonneg (pow_nonneg a.le 3) (mass_nn A))
  linarith only [best G h κ v A,t,g,rc]

#print axioms accumulate
#print axioms Record.improve
end Bounds1178.Energy
