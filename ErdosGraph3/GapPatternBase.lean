import ErdosGraph3.GapLocalCost

/-!
# Arbitrary forbidden patterns on a constraint

For each constraint B the family C B lists the forbidden red subsets.
Only constraints entirely contained in the current domain are tested.
-/

noncomputable section
namespace RamseyGaps.Pattern
open Finset Real
open RamseyGaps.Local (System active)
open scoped Classical

variable {V : Type} {F : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b d : ℕ} {a z M : ℝ}
  {C : Finset V → Finset (Finset V)}

def good (C : Finset V → Finset (Finset V)) (F : Finset (Finset V)) (S : Finset V) :=
  S.powerset.filter fun T => ∀ B ∈ F, B ⊆ S → T ∩ B ∉ C B

lemma mem_good : T ∈ good C F S ↔ T ⊆ S ∧
    ∀ B ∈ F, B ⊆ S → T ∩ B ∉ C B := by
  simp only [good,mem_filter,mem_powerset]

lemma restrict (g : T ∈ good C F S) (u : U ⊆ S) : T ∩ U ∈ good C F U := by
  refine mem_good.mpr ⟨inter_subset_right,fun B i j => ?_⟩
  rw [inter_assoc,inter_eq_right.mpr j]
  exact (mem_good.mp g).2 B i (j.trans u)

def extensions (C : Finset V → Finset (Finset V)) (F : Finset (Finset V))
    (S : Finset V) (x : V) :=
  good C F S ∪ (good C F S).image (insert x)

lemma extensions_size (C : Finset V → Finset (Finset V)) (F : Finset (Finset V)) (e : x ∉ S) :
    #(extensions C F S x) = 2 * #(good C F S) := by
  have l : ∀ T ∈ good C F S, x ∉ T := fun _ i a => e ((mem_good.mp i).1 a)
  have g : Disjoint (good C F S) ((good C F S).image (insert x)) := by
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
end RamseyGaps.Pattern
