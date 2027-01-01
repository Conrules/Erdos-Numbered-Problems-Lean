import ErdosGraph3.RigidSystemsSize

/-!
# A sufficient reduction for three extra edges

For large n and a graph containing K_n, failure of the
comparison has an exact test. In particular it would suffice
to pass from multiplicity n−2 to multiplicity two, possibly
changing the underlying colouring. This implication is an
explicit hypothesis.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {V W : Type} {C : SimpleGraph W} {G : SimpleGraph V}
  {n d k t : ℕ} {A B : Finset V} {S T X Y Z D P Q : Finset W}
  {v w : W} {x y r : V} {F : Fin n → Finset W}

variable {J : Finset (W ⊕ Fin n)}

open Bounds87 Three
variable [Fintype V]


variable [DecidableRel G.Adj]

theorem failure_iff (p : 192 ≤ n) (q : 4*n ≤ R n 3) (c : G.IsNClique n A) (l : t ≤ 3)
    (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t) :
    diagonalGraphRamsey (knPlusTEdges n t) < diagonalGraphRamsey G ↔
    t = 3 ∧ Triangle G A ∧ ExistsFamily n (n-2) ∧
    diagonalGraphRamsey (knPlusTEdges n 3) = RamseyGaps.diag n := by
  have s : Wide n := ⟨by omega,q⟩
  constructor
  · intro a
    obtain ⟨rfl,v,_,m,e⟩ := obstruction p c l u b a
    exact ⟨rfl,v,(extra_iff s c v).mp e,m⟩
  rintro ⟨rfl,v,f,k⟩
  rw [k]
  exact (triangle_iff s c v).mpr f

theorem erdos_545_family (p : 192 ≤ n) (q : 4*n ≤ R n 3) (c : G.IsNClique n A)
    (l : t ≤ 3) (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard = n.choose 2+t)
    (a : ExistsFamily n (n-2) → ExistsFamily n 2) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) := by
  by_contra! z
  obtain ⟨_,_,h,e⟩ := (failure_iff p q c l u b).mp z
  exact (low_multiplicity (by omega) (a h)).ne e.symm

#print axioms failure_iff
#print axioms erdos_545_family
end Bounds545.Rigid
