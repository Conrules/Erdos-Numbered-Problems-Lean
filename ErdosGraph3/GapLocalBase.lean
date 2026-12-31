import ErdosGraph3.GapRamseyBase

/-!
# Partial two-colourings and one more variable

Represent a colouring of S by its red subset. A constraint
is active when all its variables are present. Good colourings
are closed under restriction to smaller domains.
-/

noncomputable section
namespace RamseyGaps.Local
open Finset Real
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z : ℝ}

def good (F : Finset (Finset V)) (S : Finset V) :=
  S.powerset.filter fun T => ∀ B ∈ F, B ⊆ S → ¬B ⊆ T ∧ ¬Disjoint B T

lemma mem_good : T ∈ good F S ↔ T ⊆ S ∧
    ∀ B ∈ F, B ⊆ S → ¬B ⊆ T ∧ ¬Disjoint B T := by
  simp only [good,mem_filter,mem_powerset]

lemma restrict (g : T ∈ good F S) (u : U ⊆ S) : T ∩ U ∈ good F U := by
  refine mem_good.mpr ⟨inter_subset_right,fun B i j => ?_⟩
  obtain ⟨a,b⟩ := (mem_good.mp g).2 B i (j.trans u)
  refine ⟨fun h => a (h.trans inter_subset_left),fun h => b ?_⟩
  exact disjoint_left.mpr fun x e f => disjoint_left.mp h e (mem_inter.mpr ⟨f,j e⟩)

def extensions (F : Finset (Finset V)) (S : Finset V) (x : V) :=
  good F S ∪ (good F S).image (insert x)

lemma extensions_size (F : Finset (Finset V)) (e : x ∉ S) :
    #(extensions F S x) = 2 * #(good F S) := by
  have l : ∀ T ∈ good F S, x ∉ T := fun _ i a => e ((mem_good.mp i).1 a)
  have g : Disjoint (good F S) ((good F S).image (insert x)) := by
    rw [disjoint_left]
    intro T i j
    obtain ⟨U,_,rfl⟩ := mem_image.mp j
    exact l _ i (mem_insert_self _ _)
  rw [extensions,card_union_of_disjoint g,card_image_of_injOn,two_mul]
  intro T i U j h
  simpa only [erase_insert (l T i),erase_insert (l U j)] using
    congrArg (fun A : Finset V => A.erase x) h
#print axioms restrict
#print axioms extensions_size
end RamseyGaps.Local
