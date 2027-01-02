import ErdosGraph3.BipartiteCubicBase

/-!
# Turning a symmetric cover into an edge labelling

Choose using the ordered endpoints of each unordered pair.
Arrays with two rows and no three common columns give seeds.
-/

noncomputable section
namespace Bounds558.Cubic
open Finset SimpleGraph Real
open scoped Classical

variable {U V W I J : Type} {n m k r t s q d p : ℕ} {C : I → V → V → Prop}

open Moment (R forced)

theorem Admits.avoid (h : Admits n k) (b : m ≤ n) : ¬ Forces k 3 3 m := by
  obtain ⟨C,z⟩ := h.shrink b le_rfl
  let A (x y : Fin m) := (z.full (min x y) (max x y)).choose
  have sym (x y) : A y x = A x y := by simp only [A,min_comm y x,max_comm y x]
  let D : TopEdgeLabeling (Fin m) (Fin k) :=
    EdgeLabeling.mk (fun x y _ => A x y) (fun x y _ => sym x y)
  have g (i) (x y) (w : (D.labelGraph i).Adj x y) : C i x y := by
    obtain ⟨_,e⟩ := (TopEdgeLabeling.labelGraph_adj _ _).mp w
    change A x y = i at e
    rw [←e]
    have u : C (A x y) (min x y) (max x y) := (z.full _ _).choose_spec
    rcases le_total x y with a|a
    · rwa [min_eq_left a,max_eq_right a] at u
    rw [min_eq_right a,max_eq_left a] at u
    exact z.flip _ _ _ u
  intro u
  obtain ⟨i,⟨f⟩⟩ := u D
  exact z.free i (fun j => f (.inl j)) (fun j => f (.inr j))
    (fun _ _ e => Sum.inl.inj (f.injective e)) (fun _ _ e => Sum.inr.inj (f.injective e))
    (fun _ _ => g _ _ _ (f.toHom.map_rel' (by simp [completeBipartiteGraph])))

theorem Admits.lower (h : Admits n k) (a : 1 ≤ k) : n < R k 3 3 :=
  lt_of_not_ge fun b => h.avoid b (forced a (by decide) (by decide))

theorem pair (h : Palette.Admits n k 2) : Admits n k := by
  obtain ⟨A,z⟩ := h
  refine ⟨fun i x y => A x y = i,fun i x y w => (z.symm x y).trans w,
    fun x y => ⟨_,rfl⟩,?_⟩
  intro i f g a b v
  exact z.sparse (a.ne (by decide : (0:Fin 3) ≠ 1)) i g b (v 0) (v 1)

theorem seed (h : IsPrimePow k) (a : n ≤ k^2) : Admits n k :=
  pair (Palette.square h a (by decide))

#print axioms Admits.avoid
#print axioms Admits.lower
#print axioms pair
#print axioms seed
end Bounds558.Cubic
