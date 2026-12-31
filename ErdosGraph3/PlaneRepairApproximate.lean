import ErdosGraph3.PlaneRepairPlane

/-!
# Equivalent approximate blocking formulations of #1159

For any fixed d ≥ 3 the question is equivalent to allowing
up to (q+1)^(1−2/d) missed lines with an absolute intersection
bound. This generalizes the square-root target in the
open-math-agents reduction for Erdos1159.erdos_1159 (R1.H2.R1.H1).
The equivalence does not give a constant construction.
-/

noncomputable section
namespace Bounds1159
open Finset Filter Real
open scoped Classical

open Configuration
open Configuration.ProjectivePlane

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
  {S : Finset P} {d C : ℕ} {x : ℝ}

def Question : Prop :=
  ∃ C : ℕ, 1 < C ∧ ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
    ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
      1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C

def Approximate (d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
    ∀ _ : ProjectivePlane P L, ∃ S : Finset P,
      Bounded (blocks P : L → _) S C ∧
      (missed (blocks P : L → _) S).card^d * (order P L+1)^2 ≤ (order P L+1)^d

theorem question_iff (h : 3 ≤ d) : Question ↔ Approximate d := by
  constructor
  · rintro ⟨C,_,g⟩
    refine ⟨C,?_⟩
    intro P L i f t r
    obtain ⟨S,b⟩ := g P L i f t r
    have j (l : L) : 1 ≤ hits (blocks P) S.toFinset l ∧ hits (blocks P) S.toFinset l ≤ C := by
      simpa only [← incidence,Set.coe_toFinset] using b l
    have z : missed (blocks P : L → _) S.toFinset = ∅ := by
      apply eq_empty_of_forall_notMem
      intro l e
      exact (Nat.ne_of_gt (j l).1) (mem_filter.mp e).2
    refine ⟨S.toFinset,fun l => by exact_mod_cast (j l).2,?_⟩
    simp [z,zero_pow (by omega : d ≠ 0)]
  rintro ⟨C,g⟩
  refine ⟨C+d,by omega,?_⟩
  intro P L i f t r
  obtain ⟨S,b,e⟩ := g P L i f t r
  obtain ⟨T,_,v⟩ := (projective P L).upgrade h b e
  refine ⟨T,fun l => ?_⟩
  rw [incidence]
  exact ⟨v.1 l,by exact_mod_cast v.2 l⟩
#print axioms question_iff
end Bounds1159
