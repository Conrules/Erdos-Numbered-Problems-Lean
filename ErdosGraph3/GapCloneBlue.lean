import ErdosGraph3.GapCloneRed

/-!
# Blue cliques in the extended colouring

An old blue clique of maximum permitted size that
sees a duplicate in blue must already contain its
original. This forces at most one new vertex in that
case. A smaller old clique gains at most two vertices.
-/

noncomputable section
namespace RamseyGaps.Clone
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {k m n a b : ℕ}
  {z : Fin k ↪ V} {A : Finset V} {X Y : Finset (Fin k)}

variable [Fintype V]

lemma saturated (b : Limited Gᶜ univ m) (a : Gᶜ.IsClique (A : Set V))
    (l : #A = m) {v : V} (q : ∀ x ∈ A, ¬ G.Adj x v) : v ∈ A := by
  by_contra! t
  have g : Gᶜ.IsClique (↑(insert v A) : Set V) := by
    rw [coe_insert]
    exact a.insert fun x i d => ⟨d,fun e => q x i e.symm⟩
  have u := b (subset_univ _) g
  rw [card_insert_of_notMem t,l] at u
  omega

lemma blue (b : Limited Gᶜ univ m) (r : Root G z) (a : Gᶜ.IsClique (A : Set V))
    (i : #Y ≤ 2) (j : #X ≤ 1)
    (u : ∀ x ∈ A, ∀ k ∈ Y, ¬ G.Adj x (z k))
    (v : ∀ x ∈ A, ∀ k ∈ X, x ≠ z k)
    (w : ∀ i ∈ Y, ∀ j ∈ X, i = j) : #A+#Y+#X ≤ m+1 := by
  have c := b (subset_univ _) a
  have f : #A = m → ∀ i ∈ Y, z i ∈ A :=
    fun h i e => saturated b a h (fun x t => u x t i e)
  rcases X.eq_empty_or_nonempty with e|⟨x,t⟩
  · rw [e,card_empty]
    rcases c.eq_or_lt with l|l
    · have y : #Y ≤ 1 := card_le_one.mpr (fun i q j h =>
        Classical.byContradiction fun d =>
          (a (f l i q) (f l j h) (z.injective.ne d)).2 (r i j d))
      omega
    omega
  have y₀ : #Y ≤ 1 := card_le_one.mpr (fun _ q _ h => (w _ q x t).trans (w _ h x t).symm)
  rcases Y.eq_empty_or_nonempty with l|⟨y,h⟩
  · rw [l,card_empty];omega
  have e : #A ≠ m := fun l => v _ (f l y h) x t (congrArg z (w y h x t))
  omega

#print axioms saturated
#print axioms blue
end RamseyGaps.Clone
