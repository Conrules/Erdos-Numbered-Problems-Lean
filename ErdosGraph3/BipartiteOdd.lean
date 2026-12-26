import ErdosGraph3.BipartiteBlocks
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Two common neighbours and an odd prime power of colours

For every odd prime power q greater than three,

    R_q(K(2,3)) >= 2*q^2 + 1.

For q=5 this gives a colouring on 50 vertices. Compare
0xAttrition's 44-vertex example (PALOMAR-2026-12-21-000054)
and the 45-vertex sum colouring in Bipartite45. The
same-prime-power lower bound of Lazebnik and Mubayi
(https://www.math.uic.edu/~mubayi/papers/hypramsub.pdf)
has t and q powers of the same prime for K(2,t+1). Here
t=2 while q is odd. These are lower bounds only.
-/

noncomputable section
namespace Bounds558
open SimpleGraph
open scoped Classical
variable {N p k q : ℕ}

theorem field_bound (K : Type) [Field K] [Fintype K] (two : (2:K) ≠ 0)
    (sz : Fintype.card K = q) (large : 3 < q) (h : Forces q 2 3 N) :
    2*q^2+1 ≤ N := by
  obtain ⟨a,ha⟩ := parameter (K := K) two (sz.symm ▸ large)
  have b := (block_table ha two).lower sz h
  rw [Fintype.card_sum,sz,show (q+q)*q = 2*q^2 by ring] at b
  exact b

theorem odd_bound (hp : p.Prime) (odd : 2 < p) (hk : k ≠ 0) (hq : q = p^k)
    (large : 3 < q) (h : Forces q 2 3 N) : 2*q^2+1 ≤ N := by
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let : Fintype F := Fintype.ofFinite F
  have sz : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card,hq]
    exact GaloisField.card p k hk
  have two : (2:F) ≠ 0 := by
    intro e
    have t := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using e)
    exact (not_le.mpr odd) (Nat.le_of_dvd (by decide) t)
  exact field_bound F two sz large h

theorem erdos558_five_51 (h : Forces 5 2 3 N) : 51 ≤ N :=
  odd_bound (by decide : Nat.Prime 5) (by decide) (by decide : 1 ≠ 0) rfl (by decide) h

theorem avoid50 :
    ∃ C : TopEdgeLabeling (Fin 50) (Fin 5),
      ∀ i, ¬ completeBipartiteGraph (Fin 2) (Fin 3) ⊑ C.labelGraph i := by
  have no : ¬ Forces 5 2 3 50 := fun h => (by decide : ¬ 51 ≤ 50) (erdos558_five_51 h)
  obtain ⟨C,h⟩ := not_forall.mp no
  exact ⟨C,not_exists.mp h⟩

theorem erdos558_seven (h : Forces 7 2 3 N) : 99 ≤ N :=
  odd_bound (by decide : Nat.Prime 7) (by decide) (by decide : 1 ≠ 0) rfl (by decide) h

theorem erdos558_nine (h : Forces 9 2 3 N) : 163 ≤ N :=
  odd_bound (by decide : Nat.Prime 3) (by decide) (by decide : 2 ≠ 0) rfl (by decide) h

#print axioms odd_bound
#print axioms erdos558_five_51
#print axioms avoid50
#print axioms erdos558_seven
#print axioms erdos558_nine
end Bounds558
