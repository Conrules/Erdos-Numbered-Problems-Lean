import ErdosGraph3.BipartitePaletteSparse

/-!
# A symmetric colouring on the full projective line

For every pair there is exactly one permitted colour. The
inclusion of the point at infinity saves a full block of r
positions over the affine construction.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

variable {V W I J : Type} {F : Type} [Field F] {q r t k s p m n N : ℕ}
  {x y : V} {C : V → V → I}

open Bounds766.Powers Polynomial
variable {u : Labels F r t}

variable {v w z b : Point F r} {i : Fin r} {j : Fin s}
  {P : Fin r → Fin r → Fin s}

variable {c d : Fin r ⊕ Fin s}

theorem Valid.symm (g : Good P t) (h : Valid u P v w c) : Valid u P w v c := by
  cases c with
  | inl i => exact Main.symm h
  | inr j => exact ⟨by rw [flip];exact h.1,(g.symm _ _).trans h.2⟩

theorem Valid.unique (a : 0 < t) (h : Valid u P v w c) (g : Valid u P v w d) :
    c = d := by
  cases c <;> cases d
  · apply congrArg Sum.inl
    apply u.uniq
    apply mul_left_cancel₀ (pow_ne_zero t (u.nz w.1))
    apply mul_left_cancel₀ (pow_ne_zero t (u.nz v.1))
    exact (Eq.symm h).trans g
  · exact ((Main.nz h a) g.1).elim
  · exact ((Main.nz g a) h.1).elim
  exact congrArg Sum.inr (h.2.symm.trans g.2)

variable [Fintype F]

theorem paint (u : Labels F r t) (P : Fin r → Fin r → Fin s)
    (a : 0 < t) (e : t*r+1 = Fintype.card F) (v w : Point F r) :
    ∃ c, Valid u P v w c := by
  by_cases h : pairing v.2 w.2 = 0
  · exact ⟨.inr (P v.1 w.1),h,rfl⟩
  obtain ⟨i,b⟩ := representative u a e
    (pairing v.2 w.2 / (u.val v.1 * u.val w.1)) (div_ne_zero h (mul_ne_zero (u.nz _) (u.nz _)))
  rw [div_pow,div_eq_iff (pow_ne_zero _ (mul_ne_zero (u.nz _) (u.nz _))),mul_pow] at b
  refine ⟨.inl i,?_⟩
  rw [Valid,Main,b]
  ring

theorem colour (u : Labels F r t) (a : 0 < t) (e : t*r+1 = Fintype.card F)
    (h : Good P t) : ∃ C : Point F r → Point F r → Fin r ⊕ Fin s, Good C t := by
  choose C g using paint u P a e
  refine ⟨C,fun v w => Valid.unique a (g w v) (Valid.symm h (g v w)),?_⟩
  intro v w n c f i b l
  have j (k) : Valid u P v (f k) c := b k ▸ g v (f k)
  have z (k) : Valid u P w (f k) c := l k ▸ g w (f k)
  cases c with
  | inl _ => exact main_sparse (u := u) a n _ f i j z
  | inr _ => exact extra_sparse (u := u) h n _ f i j z

#print axioms Valid.symm
#print axioms Valid.unique
#print axioms paint
#print axioms colour
end Bounds558.Palette
