import ErdosGraph3.CliqueEarBound
import Mathlib.Data.Fin.Embedding

/-!
# All remaining edges at a single exterior vertex

A graph with a core of size n and just one exterior vertex
of degree at most t embeds directly in the proposed target.
-/

noncomputable section
namespace Bounds545.Three
open Finset SimpleGraph Bounds87 Bounds545.Forest Bounds545.Sparse RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


variable [Fintype V]

theorem shape_one (h : Shape G n t 1) (q : t ≤ n) : G ⊑ knPlusTEdges n t := by
  let f : Fin n ↪ Option (Fin n) := ⟨Option.some,Option.some_injective _⟩
  let S := univ.map f
  let Q := univ.map ((Fin.castLEEmb q).trans f)
  have i : Q ⊆ S := by
    intro z a
    obtain ⟨y,_,rfl⟩ := mem_map.mp a
    exact mem_map.mpr ⟨Fin.castLE q y,mem_univ _,rfl⟩
  refine h.embed (S := S) (B := {none}) (Q := Q) (by simp [S])
    (by simp) i (by simp [Q]) ?_ ?_ (by simp) ?_
  · rw [disjoint_singleton_right]
    intro z
    obtain ⟨_,_,e⟩ := mem_map.mp z
    cases e
  · intro v a w b e
    obtain ⟨y,_,rfl⟩ := mem_map.mp a
    obtain ⟨z,_,rfl⟩ := mem_map.mp b
    exact (show y ≠ z from fun j => e (congrArg f j))
  intro v a w b
  obtain ⟨y,_,rfl⟩ := mem_map.mp a
  obtain rfl := mem_singleton.mp b
  exact y.isLt

theorem single (u : #A = n) (b : Aᶜ = {x}) (s : Bounds567.deg G A x ≤ t)
    (q : t ≤ n) : diagonalGraphRamsey G ≤ diagonalGraphRamsey (knPlusTEdges n t) := by
  apply Bounds87.mono
  apply shape_one _ q
  refine ⟨A,Bounds567.near G A x,Bounds567.near_subset,u.le,s,?_,?_⟩
  · rw [show univ \ A = Aᶜ by ext; simp,b,card_singleton]
  intro y i z j a
  have e : z ∈ Aᶜ := mem_compl.mpr j
  rw [b,mem_singleton] at e
  subst z
  exact Bounds567.mem_near.mpr ⟨i,a.symm⟩

#print axioms shape_one
#print axioms single
end Bounds545.Three
