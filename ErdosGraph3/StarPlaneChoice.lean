import ErdosGraph3.StarPlaneBase
import Mathlib.Data.Finset.Sum

/-!
# One guaranteed neighbour per full column

For a point in a full column, use its column pole instead of
its own affine neighbour in that column. This avoids the loss
of one neighbour at absolute points, including in odd characteristic.
-/

noncomputable section
namespace Bounds552.Plane
open Finset SimpleGraph
open scoped Classical

variable {K : Type} [Field K] {n m k q d N : ℕ} {A : Finset K}

variable {P : Finset (Point K)}

def mark : Vertex K → K
  | .inl x => x.1
  | .inr u => u

def select (x : Point K) (u : K) : Vertex K :=
  if x.1 = u then .inr u else .inl (u,x.1*u-x.2)

lemma marked (x : Point K) : Function.LeftInverse mark (select x) := by
  intro u
  unfold select
  split <;> rfl

lemma adjacent (x : Point K) (u : K) : (graph K).Adj (.inl x) (select x u) := by
  unfold select
  split
  next h => exact ⟨by simp,h⟩
  next h =>
    refine ⟨fun w => h (congrArg Prod.fst (Sum.inl.inj w)),?_⟩
    change x.2 + (x.1*u-x.2) = _
    exact add_sub_cancel _ _

variable [Fintype K]

lemma choose_mem (l : A ×ˢ univ ⊆ P) (x : Point K) {u : K} (i : u ∈ A) :
    select x u ∈ P.disjSum A := by
  unfold select
  split
  · exact inr_mem_disjSum.mpr i
  exact inl_mem_disjSum.mpr (l (mem_product.mpr ⟨i,mem_univ _⟩))

theorem choices (l : A ×ˢ univ ⊆ P) {z : Vertex K} (j : z ∈ P.disjSum A) :
    ∃ g : A → Vertex K, Function.Injective g ∧
      ∀ u, g u ∈ P.disjSum A ∧ (graph K).Adj z (g u) := by
  cases z with
  | inl x =>
    exact ⟨fun u => select x u.val,fun _ _ h => Subtype.ext ((marked x).injective h),
      fun u => ⟨choose_mem l x u.property,adjacent x _⟩⟩
  | inr v =>
    have i := inr_mem_disjSum.mp j
    refine ⟨fun u => .inl (v,u.val),?_,?_⟩
    · exact fun _ _ h => Subtype.ext (congrArg Prod.snd (Sum.inl.inj h))
    intro u
    exact ⟨inl_mem_disjSum.mpr (l (mem_product.mpr ⟨i,mem_univ _⟩)),⟨by simp,rfl⟩⟩
#print axioms adjacent
#print axioms choices
end Bounds552.Plane
