import ErdosGraph3.EvenReeLabels

/-!
# Injectivity on each side of the incidence graph

For fixed colour the point and line maps are triangular.
Recover the first coordinate before undoing either affine
shift, and recover the last coordinate after that.
-/

noncomputable section
namespace Bounds555.Ree
open Function Bounds572 Bounds572.Twist
open scoped Classical

variable {F : Type} [Field F] {σ : F →+* F} {x y : Point F}
  {q n k d : ℕ}

variable {c : Colour F}

lemma row_inj (σ : F →+* F) (c : Colour F) : Injective (row σ c) := by
  intro x y e
  simp only [row, Prod.mk.injEq, neg_inj] at e
  obtain ⟨a,b,g,u,w⟩ := e
  rw [a,b,g,u] at w
  have t := σ.injective a
  unfold first at b
  unfold second at g
  rw [t] at b g
  exact point_ext t (add_right_cancel b) (add_right_cancel g) (σ.injective u)
    (σ.injective (sub_left_inj.mp (add_right_cancel w)))

lemma col_inj (σ : F →+* F) (c : Colour F) : Injective (col σ c) := by
  intro x y e
  simp only [col, Prod.mk.injEq, Option.some.injEq, neg_inj] at e
  obtain ⟨a,u,w,b,g⟩ := e
  rw [u,w] at g
  have t := σ.injective b
  have r := σ.injective (sub_left_inj.mp g)
  unfold first at t
  unfold second at r
  rw [a] at t r
  exact point_ext a (add_right_cancel t) (add_right_cancel r) u w
#print axioms row_inj
#print axioms col_inj
end Bounds555.Ree
