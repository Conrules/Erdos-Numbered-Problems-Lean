import ErdosGraph3.ThreeEdgesHandle
import ErdosGraph3.ColexSeparate

/-!
# When three exterior vertices remain in the peeling process

Three vertices of exterior degree at least two use up the
whole budget. No further vertices or boundary edges remain.
The exterior graph is then separated from the core.
-/

noncomputable section
namespace Bounds545.Three
open Finset SimpleGraph Bounds87 Bounds545.Forest Bounds545.Sparse RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


open Bounds558.Extremal
variable [Fintype V] [DecidableRel G.Adj]

lemma count_high (p : ∀ v, 0 < G.degree v) (i : D ⊆ Aᶜ)
    (h : ∀ x ∈ D, 2 ≤ Bounds567.deg G (A ∪ D) x) :
    #Aᶜ + #D ≤ ∑ x ∈ Aᶜ, G.degree x := by
  have q : ∑ x ∈ Aᶜ, (1 + if x ∈ D then 1 else 0 : ℕ) ≤ ∑ x ∈ Aᶜ, G.degree x := by
    refine sum_le_sum fun x _ => ?_
    split
    next j =>
      have z := (h x j).trans (Bounds567.deg_mono G (subset_univ _) x)
      rw [Bounds567.deg_univ] at z
      exact z
    next => exact p x
  rw [sum_add_distrib,←sum_filter,show Aᶜ.filter (· ∈ D) = D by
    ext x; rw [mem_filter];exact and_iff_right_of_imp fun k => i k] at q
  simpa using q

lemma outer (l : 192 ≤ n) (k : #A = n) (p : ∀ v, 0 < G.degree v)
    (b : G.edgeSet.ncard ≤ edges G A + 3) (i : D ⊆ Aᶜ) (d : 3 ≤ #D)
    (h : ∀ x ∈ D, 2 ≤ Bounds567.deg G (A ∪ D) x) :
    diagonalGraphRamsey G ≤ RamseyGaps.diag n := by
  have y := count_high p i h
  have t := budget G A
  have f := card_le_card i
  unfold edges at b
  have z := border_le G A
  have a : Shape G n 0 3 := by
    refine ⟨A,border G A,filter_subset _ _,k.le,by omega,?_,?_⟩
    · rw [show univ \ A = Aᶜ by ext;simp];omega
    intro x j r u e
    exact mem_filter.mpr ⟨j,card_pos.mpr ⟨r,mem_inter.mpr
      ⟨by rw [mem_neighborFinset];exact e,mem_compl.mpr u⟩⟩⟩
  exact a.separate (by omega) (by omega)

#print axioms count_high
#print axioms outer
end Bounds545.Three
