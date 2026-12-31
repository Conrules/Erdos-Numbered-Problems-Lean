import ErdosGraph3.BicliqueSizeBase

/-!
# From rectangles to ordinary graph copies

Map the rows and columns to the two parts. Even for a general
transfer the lack of loops forces the two image sets to be disjoint.
-/

noncomputable section
namespace Bounds560
open Finset SimpleGraph Real Bounds560.Matrix Bounds567.Packing
open scoped Classical

variable {V W Z : Type} {G F : SimpleGraph V} {X : Finset W} {Y : Finset Z}
  {m n k a b : ℕ} {r t : ℝ} {A : W → Z → Prop}

theorem transfer (f : W → V) (g : Z → V) (u : Function.Injective f)
    (v : Function.Injective g) (e : ∀ x i, A x i → G.Adj (f x) (g i))
    (h : rectangle A X Y m n) : completePair m n ⊑ G := by
  obtain ⟨S,_,s,T,_,t,d⟩ := h
  apply pair_of_adj (U := S.image f) (B := T.image g)
  · rw [card_image_of_injective _ u,s]
  · rw [card_image_of_injective _ v,t]
  intro x p y q
  obtain ⟨x,i,rfl⟩ := mem_image.mp p
  obtain ⟨y,j,rfl⟩ := mem_image.mp q
  exact e x y (d _ i _ j)

lemma host_arrows
    (w : ∀ A : Fin a → Fin b → Prop, rectangle A univ univ m n ∨
      rectangle (Matrix.flip A) univ univ m n) : arrows (host a b) m n := by
  intro R _
  let A := fun i j => R.Adj (left a b i) (right a b j)
  have u : Function.Injective (left a b) := finSumFinEquiv.injective.comp Sum.inl_injective
  have v : Function.Injective (right a b) := finSumFinEquiv.injective.comp Sum.inr_injective
  rcases w A with h|h
  · exact Or.inl (transfer _ _ u v (fun _ _ d => d) h)
  exact Or.inr (transfer _ _ u v (fun i j d => ⟨host_adj i j,d⟩) h)

theorem size_le (h : arrows (host a b) n n) : size n ≤ a*b :=
  Nat.sInf_le (s := admissible n n) ⟨a+b,host a b,host_size a b,h⟩
#print axioms transfer
#print axioms host_arrows
#print axioms size_le
end Bounds560
