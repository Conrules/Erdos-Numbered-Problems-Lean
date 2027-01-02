import ErdosGraph3.BipartitePaletteBase

/-!
# Ramsey numbers and symmetric colourings

A monochromatic copy has two distinct source rows and
an injective list of t+1 common columns. Row-difference
tables from the earlier constructions give useful inputs.
-/

noncomputable section
namespace Bounds558.Palette
open Finset SimpleGraph Real
open scoped Classical

variable {V W I J : Type} {F : Type} [Field F] {q r t k s p m n N : ℕ}
  {x y : V} {C : V → V → I}

theorem Admits.avoid (h : Admits n k t) (w : N ≤ n) : ¬ Forces k 2 (t+1) N := by
  obtain ⟨A,g⟩ := h.shrink w le_rfl le_rfl
  let B : TopEdgeLabeling (Fin N) (Fin k) :=
    EdgeLabeling.mk (fun x y _ => A x y) (fun x y _ => g.symm x y)
  have a (i : Fin k) (x y) (e : (B.labelGraph i).Adj x y) : A x y = i := by
    obtain ⟨_,v⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp e
    exact v
  intro f
  obtain ⟨i,⟨e⟩⟩ := f B
  have ne : e (.inl 0) ≠ e (.inl 1) :=
    e.injective.ne (fun h => (by decide : (0:Fin 2) ≠ 1) (Sum.inl.inj h))
  apply g.sparse ne i (fun j => e (.inr j))
  · exact fun _ _ r => Sum.inr.inj (e.injective r)
  · exact fun j => a i _ _ (e.toHom.map_rel' (by simp [completeBipartiteGraph]))
  exact fun j => a i _ _ (e.toHom.map_rel' (by simp [completeBipartiteGraph]))

theorem Admits.lower (h : Admits n k t) (w : Forces k 2 (t+1) N) : n < N :=
  lt_of_not_ge fun u => h.avoid u w

theorem lift_table [AddCommGroup I] [DecidableEq I] [Fintype V]
    (h : Table C t) : Good (tint C) t :=
  ⟨h.flip,fun _ _ => h.sparse⟩

#print axioms Admits.avoid
#print axioms Admits.lower
#print axioms lift_table
end Bounds558.Palette
