import ErdosGraph3.RamseyInverseEndpoint

/-!
# The product parameter in Erdős 627

Minimize the product of the clique and independence bounds.
The Ramsey threshold gives a definition avoiding relabelling
when passing to an arbitrary induced subgraph.
-/

noncomputable section
namespace Bounds627
open Finset SimpleGraph Real Filter RamseyGaps RamseyGaps.Inverse
open scoped Topology
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T X Y : Finset V}
  {k m n r s t a b d c i j l : ℕ} {x y z u v w ε : ℝ}

def p (n : ℕ) : ℕ :=
  sInf {q | ∃ s t : ℕ, n < R (s+1) (t+1) ∧ s*t = q}

lemma raw (h : n < R (s+1) (t+1)) : p n ≤ s*t :=
  Nat.sInf_le (s := {q | ∃ s t : ℕ, n < R (s+1) (t+1) ∧ s*t = q}) ⟨s,t,h,rfl⟩

lemma avoid (h : Avoid G S s t) : p #S ≤ s*t := raw h.small

lemma realize (n : ℕ) : ∃ s t, n < R (s+1) (t+1) ∧ s*t = p n := by
  have g : Avoid (⊥ : SimpleGraph (Fin n)) univ n n := by
    constructor <;> intro T _ _ <;> simpa only [Fintype.card_fin] using card_le_univ T
  have v : n < R (n+1) (n+1) := by simpa using g.small
  exact Nat.sInf_mem (s := {q | ∃ s t : ℕ, n < R (s+1) (t+1) ∧ s*t = q})
    ⟨n*n,n,n,v,rfl⟩

lemma p_mono : Monotone p := by
  intro n m h
  obtain ⟨s,t,g,e⟩ := realize m
  exact (raw (h.trans_lt g)).trans_eq e

lemma factors (i : 0 < n) (g : n < R (s+1) (t+1)) : 0 < s ∧ 0 < t := by
  obtain ⟨G,a⟩ := witness g
  let x : Fin n := ⟨0,i⟩
  exact ⟨a.1.pos (mem_univ x),a.2.pos (mem_univ x)⟩

lemma p_pos (i : 0 < n) : 0 < p n := by
  obtain ⟨s,t,g,e⟩ := realize n
  obtain ⟨a,b⟩ := factors i g
  exact (Nat.mul_pos a b).trans_eq e
#print axioms avoid
#print axioms realize
#print axioms p_mono
#print axioms p_pos
end Bounds627
