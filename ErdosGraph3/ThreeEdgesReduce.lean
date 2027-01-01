import ErdosGraph3.ThreeEdgesOuter
import ErdosGraph3.ThreeEdgesPair

/-!
# Reduction to one attached triangle

Let the core be any n vertices. If at most t ≤ 3 edges
are left outside the core, failure of the comparison with
the proposed target forces t = 3 and an attached triangle.
The proof classifies the first set where leaf removal stops.
-/

noncomputable section
namespace Bounds545.Three
open Finset SimpleGraph Bounds87 Bounds545.Forest Bounds545.Sparse RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}

variable [Fintype V] [DecidableRel G.Adj]

theorem reduce (p : 192 ≤ n) (k : #A = n) (l : t ≤ 3)
    (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard ≤ edges G A+t)
    (z : diagonalGraphRamsey (knPlusTEdges n t) < diagonalGraphRamsey G) :
    t = 3 ∧ Triangle G A := by
  have v := (target_lower n t).trans_lt z
  have s : #Aᶜ < #A := by
    have y := (outside (A := A) b u).2
    omega
  have j : ∀ x ∈ Aᶜ, Bounds567.deg G A x ≤ 1 := by
    intro x i
    by_contra! h
    exact z.not_ge (high (by omega) k l u b (mem_compl.mp i) h)
  have g : ¬ Grows G A Aᶜ := by
    intro a
    have y : Pattern G A Aᶜ := ⟨disjoint_compl_right,s,a⟩
    exact v.not_ge (y.diagonal (union_compl A) (by omega) k)
  unfold Grows at g
  push Not at g
  obtain ⟨D,i,a,o⟩ := g
  have h : ∀ x ∈ D, 2 ≤ Bounds567.deg G (A ∪ D) x :=
    fun x m => Nat.lt_of_not_ge (fun f => o x m (Bridge.end_size.mpr f))
  have q := nontrivial (disjoint_compl_right.mono_right i) a (fun x m => j x (i m)) h
  have e : #D = 2 := by
    by_contra! w
    exact v.not_ge (outer p k u (by omega) i (by omega) h)
  obtain ⟨y,x,r,r₁,r₂,tie⟩ := remain u b l i (fun x m => j x (i m)) h e
  by_cases f : r₁ = r₂
  · subst r₂; exact ⟨y,x,r,r₁,tie⟩
  exact (v.not_ge ((tie.model (by omega) (iff_of_false f (by decide : false ≠ true))).bound
    k (by omega) (union_compl A))).elim

theorem three (p : 192 ≤ n) (k : #A = n) (l : t ≤ 3)
    (u : ∀ x, 0 < G.degree x) (b : G.edgeSet.ncard ≤ edges G A+t) :
    diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) + 1 := by
  by_cases h : diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t)
  · omega
  obtain ⟨_,x,y,r,g⟩ := reduce p k l u b (lt_of_not_ge h)
  have a := (g.model (by omega) (by simp : r = r ↔ true = true)).bound
    k (by omega) (union_compl A)
  exact a.trans (Nat.add_le_add_right (target_lower n t) 1)

#print axioms reduce
#print axioms three
end Bounds545.Three
