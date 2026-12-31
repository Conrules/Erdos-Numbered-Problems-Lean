import ErdosGraph3.GapTraceMass

/-!
# A weighted Ramsey estimate on a prescribed blue clique

The blue clique can have any size. The exponent n
records how many further vertices a maximum blue clique
could have. At n = 0 only the factor 1+p remains.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

theorem moment (q : 0 < p) (r : p ≤ 1) (s : B ⊆ S) (c : Gᶜ.IsClique (B : Set V))
    (g : Avoid G S m (#B+n)) :
    mass G S B p ≤ (1+p)^(m + #B) * (1+p⁻¹)^n := by
  induction B using Finset.induction_on generalizing S n with
  | empty =>
    simp only [card_empty,zero_add] at g
    have h := (Nat.cast_le.mpr g.binomial.le : (#S:ℝ) ≤ (↑((m+n).choose m):ℝ))
    simpa [mass,ball] using h.trans (tilted_choose q m n)
  | @insert x B i ih =>
    have a := insert_subset_iff.mp s
    have b : Gᶜ.IsClique (B : Set V) :=
      fun y j z k e => c (mem_insert_of_mem j) (mem_insert_of_mem k) e
    have t : B ⊆ S.filter (Gᶜ.Adj x) := by
      intro y j
      exact mem_filter.mpr ⟨a.2 j,c (mem_insert_self _ _) (mem_insert_of_mem j)
        (fun e => i (e ▸ j))⟩
    rw [card_insert_of_notMem i,show #B+1+n = #B+n+1 by omega] at g
    have w : Avoid G (S.filter (Gᶜ.Adj x)) m (#B+n) :=
      ⟨g.1.restrict (filter_subset _ _),
        g.2.drop (filter_subset _ _) a.1 (fun _ e => (mem_filter.mp e).2)⟩
    have u := ih t b w
    rw [Nat.add_assoc] at g
    have v := ih a.2 b g
    rw [split G S p i,card_insert_of_notMem i,← Nat.add_assoc,← blend q]
    exact add_le_add (mul_le_mul_of_nonneg_left v (sq_nonneg _))
      (mul_le_mul_of_nonneg_left u (by nlinarith))
#print axioms moment
end RamseyGaps.Trace
