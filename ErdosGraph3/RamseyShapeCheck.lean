import ErdosGraph3.RamseyShapeCatalogue

/-!
# A finite verification principle for stepping up

A passing test either has gap below the requested threshold or
finds a deletion sequence giving a forced edge of a different
colour. No completeness of the search for witnesses is needed.
-/

noncomputable section
namespace Bounds562.Step
open Finset Bounds86 Bounds564.Cube
open scoped Classical

open Shape

variable {n k m r i j : ℕ} {p q t u v w x y : Shape}

variable {f : Shape → Bool} {b : Bool} {d : ℕ}

def witness (f : Shape → Bool) (b : Bool) : ℕ → Shape → Bool
  | 0, t => decide (0 < gap t) && (f t != b)
  | i+1, t => (peel t).any (witness f b i)

lemma witness_minor (h : witness f b i t) :
    ∃ u, Minor u t ∧ mass u + i = mass t ∧ 0 < gap u ∧ f u ≠ b := by
  induction i generalizing t with
  | zero =>
    simp only [witness,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    exact ⟨t,.refl _,rfl,h⟩
  | succ i a =>
    rw [witness] at h
    obtain ⟨v,m,k⟩ := List.any_eq_true.mp h
    obtain ⟨u,y,g,q⟩ := a k
    obtain ⟨e,l⟩ := peeled m
    exact ⟨u,y.trans e,by omega,q⟩

def passes (f : Shape → Bool) (b : Bool) (d i : ℕ) (t : Shape) :=
  decide (gap t < d) || witness f b i t

def check (f : Shape → Bool) (r m d : ℕ) (b : Bool) :=
  (catalogue (m-1)).all (passes f b d (m-(r+1)))

theorem certificate (a : r < m) (h : check f r m d b) :
    Cert (by_shape f) r m d b := by
  intro t l e g
  have v := List.all_eq_true.mp h t (listed (show mass t = m-1+1 by omega))
  simp only [passes,Bool.or_eq_true,decide_eq_true_eq] at v
  obtain ⟨u,y,z,p,q⟩ := witness_minor (v.resolve_left e.not_gt)
  exact q (forced g y (by omega) p)

#print axioms witness_minor
#print axioms certificate
end Bounds562.Step
