import ErdosGraph3.SquareThinSparse
import ErdosGraph3.ChromaRamseyMono

/-!
# The four-vertex edge cap excludes a four-cycle

This gives the easy direction of the comparison. Small H
produces a graph witnessing a lower bound on the four-cycle
versus clique Ramsey number.
-/

noncomputable section
namespace Bounds667.Square
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds552 (Thin thin_of_no_cycle)
open Bounds544.Shearer (deg)
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w u : V} {n N m k p q r t a b d i j : ℕ}

open Bounds87 (graphRamsey avoid_lower)

lemma thin_of_cap [Fintype V] (h : Limit G 4 3) : Thin G := by
  intro x y a b e j l u v
  have d : #(near G univ x ∩ near G univ y) < 2 :=
    h.pair (p := 2) (by decide) e
  apply card_le_one.mp (Nat.le_of_lt_succ d)
  · exact mem_inter.mpr ⟨mem_near.mpr ⟨mem_univ _,j⟩,mem_near.mpr ⟨mem_univ _,l⟩⟩
  exact mem_inter.mpr ⟨mem_near.mpr ⟨mem_univ _,u⟩,mem_near.mpr ⟨mem_univ _,v⟩⟩

lemma no_cycle (h : Thin G) : ¬ cycleGraph 4 ⊑ G := by
  rintro ⟨f⟩
  have a : G.Adj (f 0) (f 1) := f.toHom.map_rel' (by decide)
  have b : G.Adj (f 2) (f 1) := f.toHom.map_rel' (by decide)
  have c : G.Adj (f 0) (f 3) := f.toHom.map_rel' (by decide)
  have d : G.Adj (f 2) (f 3) := f.toHom.map_rel' (by decide)
  exact f.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    (h (f.injective.ne (by decide)) a b c d)

abbrev R4 (k : ℕ) := graphRamsey (cycleGraph 4) (completeGraph (Fin k))

theorem ramsey_lower (n : ℕ) : n < R4 (H 4 3 n + 1) := by
  obtain ⟨G,h,g⟩ := extremal (p := 4) (r := 3) (q := 3) (by decide) n
  have t : (completeGraph (Fin (H 4 3 n + 1))).Free Gᶜ := by
    intro i
    rw [limited_iff] at g
    apply not_not.mpr g
    rw [not_cliqueFree_iff_top_isContained]
    exact i
  simpa only [Fintype.card_fin] using avoid_lower G (no_cycle (thin_of_cap h)) t
#print axioms thin_of_cap
#print axioms no_cycle
#print axioms ramsey_lower
end Bounds667.Square
