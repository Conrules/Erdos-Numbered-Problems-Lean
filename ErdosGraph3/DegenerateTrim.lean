import ErdosGraph3.DegeneratePair

/-!
# A common blue neighbourhood across a sparse pair

Delete closed red neighbourhoods to ensure disjointness
as well as all blue crossings. Each test vertex costs
at most a 2/r proportion.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}

lemma closed (w : r ≤ #U) (e : r * deg C U v < #U) :
    r * #(Trace.ball C U v) ≤ 2*#U := by
  have h : #(Trace.ball C U v) ≤ deg C U v + 1 := Trace.ball_le C U v
  have a := Nat.mul_le_mul_left r h
  rw [mul_add,mul_one] at a
  omega

lemma trim (u : r ≤ #U) (p : 0 < r) (h : 4*#T ≤ r)
    (q : ∀ x ∈ T, r * deg C U x < #U) :
    ∃ J ⊆ U, #U ≤ 2*#J ∧ Disjoint T J ∧ ∀ x ∈ T, ∀ y ∈ J, Cᶜ.Adj x y := by
  let B := T.biUnion (Trace.ball C U)
  have a : B ⊆ U := by
    intro y i
    obtain ⟨x,_,g⟩ := mem_biUnion.mp i
    exact (Trace.mem_ball.mp g).1
  have j : r * #B ≤ #T * (2*#U) := by
    refine (Nat.mul_le_mul_left r card_biUnion_le).trans ?_
    rw [mul_sum]
    simpa only [sum_const,smul_eq_mul] using (sum_le_sum (s := T)
      fun x i => closed u (q x i))
  have s : 2*#B ≤ #U := by
    apply le_of_mul_le_mul_left _ p
    linarith only [j,Nat.mul_le_mul_right (#U) h]
  have t : ∀ x ∈ T, ∀ y ∈ U \ B, Cᶜ.Adj x y := by
    intro x i y k
    obtain ⟨l,v⟩ := mem_sdiff.mp k
    by_contra e
    exact v (mem_biUnion.mpr ⟨x,i,Trace.mem_ball.mpr ⟨l,e⟩⟩)
  refine ⟨U \ B,sdiff_subset,?_,disjoint_left.mpr (fun _ i e => Cᶜ.irrefl (t _ i _ e)),t⟩
  have w := card_sdiff_add_card_eq_card a
  omega

lemma unite (a : C.IsClique (T : Set W)) (b : C.IsClique (U : Set W))
    (h : ∀ x ∈ T, ∀ y ∈ U, C.Adj x y) : C.IsClique (↑(T ∪ U) : Set W) := by
  intro x i y j e
  rcases mem_union.mp i with p|p <;> rcases mem_union.mp j with q|q
  · exact a p q e
  · exact h x p y q
  · exact (h y q x p).symm
  exact b p q e

#print axioms closed
#print axioms trim
#print axioms unite
end Bounds545.Sparse
