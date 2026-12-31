import ErdosGraph3.ShadowTrimAssign

/-!
# Uniform trimming and lifting a forbidden configuration

After allocating tickets, choose a uniform subedge at each
edge. For new uniformity at least two this is injective.
A witness on k trimmed edges lifts at a cost of at most kd
additional vertices.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

structure Shrink (H : Finset (Finset V)) (r d : ℕ) (T : Finset V → Finset V) : Prop where
  sub : ∀ ⦃e⦄, e ∈ H → T e ⊆ e
  size : ∀ ⦃e⦄, e ∈ H → #(T e) = r-d
  small : ∀ ⦃e f⦄, e ∈ H → f ∈ H → e ≠ f → #(T e ∩ T f) ≤ 1

lemma shrink [Fintype V] (s : ∀ e ∈ H, #e = r) (a : ∀ e ∈ H, load H e ≤ 2*d) :
    ∃ T, Shrink H r d T := by
  obtain ⟨R,p,q⟩ := allocation a
  have t : ∀ e ∈ H, ∃ j ⊆ e \ cut R e, #j = r-d := by
    intro e m
    apply exists_subset_card_eq
    have y := le_card_sdiff (cut R e) e
    rw [s e m] at y
    have u := cut_size p q e
    omega
  let T := fun e => if m : e ∈ H then (t e m).choose else ∅
  have b : ∀ e ∈ H, T e ⊆ e \ cut R e ∧ #(T e) = r-d := by
    intro e m
    dsimp only [T]
    rw [dif_pos m]
    exact (t e m).choose_spec
  refine ⟨T,fun e m => (b e m).1.trans sdiff_subset,fun e m => (b e m).2,?_⟩
  intro e f i j l
  exact (card_le_card (inter_subset_inter (b e i).1 (b f j).1)).trans (cut_linear q i j l)

variable {T : Finset V → Finset V}

lemma Shrink.inj (g : Shrink H r d T) (p : d+2 ≤ r) : Set.InjOn T H := by
  intro e i f j w
  by_contra v
  have z := g.small i j v
  rw [w,inter_self,g.size j] at z
  omega

lemma Shrink.linear (g : Shrink H r d T) : IsLinear (H.image T) := by
  intro e i f j v
  obtain ⟨e,m,rfl⟩ := mem_image.mp i
  obtain ⟨f,u,rfl⟩ := mem_image.mp j
  exact g.small m u (fun h => v (congrArg T h))

lemma Shrink.cover (g : Shrink H r d T) (p : ∀ e ∈ H, #e = r) (s : F ⊆ H) :
    #(F.biUnion id) ≤ #((F.image T).biUnion id) + #F*d := by
  let D := (F.image T).biUnion id
  have t : ∀ e ∈ F, #(D ∪ e) ≤ #D+d := by
    intro e i
    have b : T e ⊆ D ∩ e := subset_inter
      (fun _ v => in_union (mem_image_of_mem T i) v) (g.sub (s i))
    have m := card_le_card b
    have y := card_union_add_card_inter D e
    rw [g.size (s i)] at m
    rw [p e (s i)] at y
    omega
  exact (card_le_card subset_union_right).trans (extend_many t)

#print axioms shrink
#print axioms Shrink.inj
#print axioms Shrink.linear
#print axioms Shrink.cover
end Bounds1178.Trim
