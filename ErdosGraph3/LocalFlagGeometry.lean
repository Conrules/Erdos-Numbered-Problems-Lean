import ErdosGraph3.LocalFlagJoint
import ErdosGraph3.LocalFlagTriangle
import ErdosGraph3.LocalFlagHost

/-!
# A finite flag construction for off-diagonal Ramsey graphs

Over a finite field the incidence relation is a dot product of
one. For any clique in the ordered graph, incidence holds on
and above the diagonal and fails below. This gives the
triangular independence certificate of LocalFlagTriangle.

Based on Bradač, https://arxiv.org/abs/2605.28793, with a
nonprojective incidence system and a different counting bound.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open scoped Matrix

variable {F : Type} [Field F] {d n m L q : ℕ}

open RamseyGaps
variable [Fintype F]

def geometry (F : Type) [Field F] [Fintype F] (d : ℕ) (h : 4 ≤ Fintype.card F) :
    Board (Point F d) (Fintype.card F) (Fintype.card F ^ d) where
  I := linked
  symm := symmetry
  base := h
  size := by rw [point_size];omega
  degree x := row_size x
  common x y e := by
    refine le_trans (le_of_eq ?_) (joint x y e)
    congr 2
    ext z
    simp only [mem_inter]

theorem clique (h : 4 ≤ Fintype.card F) (c : Fin n → (geometry F d h).Flag) :
    Limited ((geometry F d h).host c) univ d := by
  intro T _ s
  let a : T → Fin d → F := fun i => (c i.val).1.1.val
  let b : T → Fin d → F := fun i => (c i.val).1.2.val
  have f (i j : T) (u : i < j) : (geometry F d h).arc (c i.val) (c j.val) :=
    (geometry F d h).arc_of_adj u (s i.property j.property (show i.val ≠ j.val from
      fun e => u.ne (Subtype.ext e)))
  have w (i j : T) (u : i ≤ j) : a i ⬝ᵥ b j = 1 := by
    rcases u.eq_or_lt with rfl|v
    · exact (c i.val).property
    exact (f i j v).1
  have v (i j : T) (u : i < j) : a j ⬝ᵥ b i ≠ 1 := (f i j u).2
  simpa only [Fintype.card_coe] using capacity (separate w v)

theorem over_field (F : Type) [Field F] [Fintype F] (h : 4 ≤ Fintype.card F) (p : 1 ≤ d)
    (w : Fintype.card F ^ d ≤ 2^L) (v : n ≤ Fintype.card F ^ d * (L+1)^3) :
    ∃ G : SimpleGraph (Fin n), Limited G univ d ∧
      Limited Gᶜ univ (length (Fintype.card F) L - 1) := by
  have a : 2 ≤ Fintype.card F ^ d :=
    (show 2 ≤ Fintype.card F ^ 1 by rw [pow_one];omega).trans
      (Nat.pow_le_pow_right (by omega) p)
  have b : Fintype.card F ^ d ≤ 2 * Fintype.card (Point F d) := by
    rw [point_size];omega
  obtain ⟨c,t⟩ := (geometry F d h).independent w (by omega) b v
  exact ⟨_,clique h c,t⟩

#print axioms clique
#print axioms over_field
end Bounds667.Flags
