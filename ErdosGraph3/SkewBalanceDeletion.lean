import ErdosGraph3.SkewTailLocal

/-!
# Density under deletion of one vertex

Every ordered edge survives all but two of the deletions.
-/

noncomputable section
namespace Bounds563.Balance
open Finset SimpleGraph Real Bounds563.Entropy RamseyGaps.Local
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {B S X Y E : Finset V} {T : Finset (Finset V)}
  {x y : V} {m n k b d : ℕ} {α p q c : ℝ}

lemma remove (G : SimpleGraph V) (i : x ∈ S) :
    mass G S = mass G (S.erase x) + 2 * (#(near G x S):ℝ) := by
  have v : Disjoint (S.erase x) {x} := by simp
  have j := mass_add G v
  have e : S.erase x ∪ {x} = S := by rw [union_comm,singleton_union,insert_erase i]
  have q : mass G {x} = 0 := by simp [mass,arcs,near]
  have h : near G x (S.erase x) = near G x S := by
    ext y
    simp only [mem_near,mem_erase]
    exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨a.2.ne.symm,a.1⟩,a.2⟩⟩
  rw [e,q,add_zero] at j
  simpa only [arcs,sum_singleton,h] using j

theorem deletion_sum (G : SimpleGraph V) (S : Finset V) :
    ∑ x ∈ S, mass G (S.erase x) = ((#S:ℝ)-2) * mass G S := by
  have f (x : V) (i : x ∈ S) :
      mass G (S.erase x) + 2 * (#(near G x S):ℝ) = mass G S := (remove G i).symm
  have r := sum_congr rfl f
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at r
  change (∑ x ∈ S, mass G (S.erase x)) + 2 * mass G S = _ at r
  linarith only [r]
#print axioms remove
#print axioms deletion_sum
end Bounds563.Balance
