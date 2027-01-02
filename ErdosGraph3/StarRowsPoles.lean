import ErdosGraph3.StarRowsBinary

/-!
# Omitting any subset of nonzero poles in characteristic two

Only the zero column contains absolute points. Keep all
affine points and any set of poles containing the zero pole.
Each point then has at least q distinct neighbours.
-/

noncomputable section
namespace Bounds552.Rows
open Finset SimpleGraph Real
open scoped Classical

open Plane
variable {K : Type} [Field K] [Fintype K] {n m k q d N r : ℕ} {A S : Finset K} {P : Finset (Point K)}

def replacement (x : Point K) (u : K) : Vertex K :=
  if x = (u,x.1*u-x.2) then .inr u else .inl (u,x.1*u-x.2)

omit [Fintype K] in
lemma marked (x : Point K) :
    Function.LeftInverse mark (replacement x) := by
  intro u
  unfold replacement
  split <;> rfl

lemma replace_mem (c : (2:K) = 0) (v : 0 ∈ A) (x : Point K) (u : K) :
    replacement x u ∈ (univ : Finset (Point K)).disjSum A ∧
    (graph K).Adj (.inl x) (replacement x u) := by
  rw [replacement]
  split
  next e =>
    have f : x.1 = u := congrArg Prod.fst e
    have g : x.2 = x.1*u - x.2 := congrArg Prod.snd e
    have p : u*u = 0 := by
      rw [f] at g
      calc
        _ = 2*x.2 := by linear_combination -g
        _ = 0 := by rw [c,zero_mul]
    have b := eq_zero_of_mul_self_eq_zero p
    exact ⟨inr_mem_disjSum.mpr (b.symm ▸ v),⟨by simp,f⟩⟩
  next e =>
    exact ⟨inl_mem_disjSum.mpr (mem_univ _),⟨fun r => e (Sum.inl.inj r),
      show x.2+(x.1*u-x.2) = _ from add_sub_cancel _ _⟩⟩

abbrev everything (A : Finset K) := (univ : Finset (Point K)).disjSum A

lemma pole_degree (c : (2:K) = 0) (v : 0 ∈ A) (z : ↥(everything A)) :
    Fintype.card K ≤ (Plane.restrict (everything A)).degree z := by
  have p : ∃ f : K → Vertex K, Function.Injective f ∧
      ∀ u, f u ∈ everything A ∧ (graph K).Adj z.val (f u) := by
    rcases z with ⟨x|y,h⟩
    · exact ⟨replacement x,(marked x).injective,replace_mem c v x⟩
    exact ⟨fun u => .inl (y,u),fun i j e => congrArg Prod.snd (Sum.inl.inj e),
      fun u => ⟨inl_mem_disjSum.mpr (mem_univ _),⟨by simp,rfl⟩⟩⟩
  obtain ⟨f,i,j⟩ := p
  let g : K → (Plane.restrict (everything A)).neighborSet z :=
    fun u => ⟨⟨f u,(j u).1⟩,(j u).2⟩
  have t : Function.Injective g := fun a b e => i
    (congrArg Subtype.val (congrArg Subtype.val e))
  simpa only [card_neighborSet_eq_degree] using Fintype.card_le_of_injective g t
#print axioms replace_mem
#print axioms pole_degree
end Bounds552.Rows
