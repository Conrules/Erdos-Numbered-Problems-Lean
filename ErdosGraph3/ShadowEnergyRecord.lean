import ErdosGraph3.ShadowEnergyStep
import ErdosGraph3.ShadowEnergyCap

/-!
# One step of the disjoint selection process

The record contains a lower bound for the cumulative gain
and a uniform upper bound on perturbed scores. The next
step uses at least r|A| previously unused columns.
-/

noncomputable section
namespace Bounds1178.Energy
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {B : V → V → Finset V}
  {h κ : ℕ} {i x y z : V} {A S T C : Finset V}
  {u v w : V → ℝ} {r ε δ ρ L : ℝ}

def Record (G : SimpleGraph V) (h κ : ℕ) (r ρ L : ℝ) (A C : Finset V) : Prop :=
  ∃ w, Cap G h κ ρ L (mean G A) C w ∧ r^3*mass A*mass C ≤ ∑ x ∈ A, w x

lemma origin (e : Uniform G h κ ρ L) : Record G h κ r ρ L A ∅ := by
  exact ⟨_,e.start _,by simp [mass]⟩

lemma Record.grow (q : Record G h κ r ρ L A C)
    (b : System G B h κ) (p : 1 ≤ h) (a : 0 < r)
    (d : 2 ≤ r^2*mass A)
    (t : 4*(h:ℝ)*r*order V*mass A < ∑ x ∈ A, score G h κ (mean G A) x)
    (c : mass C ≤ r*order V) :
    ∃ D, Record G h κ r ρ (2*L) A D ∧ mass C + r*mass A ≤ mass D := by
  obtain ⟨w,j,g⟩ := q
  obtain ⟨i,k⟩ := b.many p a t c
  let S := select G B h κ r A C i
  have u : S ⊆ A := filter_subset _ _
  have m (x : V) (y : x ∈ S) := b.selected_adj a y
  have f := fresh G B h κ r A C i
  have o : mass (C ∪ support B i S) = mass C + mass (support B i S) := by
    exact_mod_cast card_union_of_disjoint f.symm
  have z := j.extend f (fun _ n => times_zero n) S r
  refine ⟨C ∪ support B i S,⟨_,z,?_⟩,?_⟩
  · have v := b.step_gain p a m (fun _ l => (selected l).2.1) k.le d
    rw [o,addGain_sum u,mul_add]
    exact add_le_add g v
  rw [o]
  exact add_le_add le_rfl (k.le.trans (b.support_large p m))

#print axioms origin
#print axioms Record.grow
end Bounds1178.Energy
