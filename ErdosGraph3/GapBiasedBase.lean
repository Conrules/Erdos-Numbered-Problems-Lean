import ErdosGraph3.GapLocalCliques

/-!
# Two distinct families of forbidden sets

The variables in T are red and those in S minus T are
blue. Forbid every all-red member of F and every all-blue
member of H, allowing the two sizes to differ.
-/

noncomputable section
namespace RamseyGaps.Biased
open Finset Real RamseyGaps.Local
open scoped Classical

variable {V : Type} {F H C D : Finset (Finset V)} {S T B U : Finset V}
  {x y : V} {m n k b c d r s : ℕ} {a w z : ℝ}

def safe (F : Finset (Finset V)) (T : Finset V) := ∀ B ∈ F, ¬B ⊆ T

lemma smaller (h : safe F T) (e : U ⊆ T) : safe F U :=
  fun B i t => h B i (t.trans e)

def valid (F H : Finset (Finset V)) (S : Finset V) :=
  S.powerset.filter fun T => safe F T ∧ safe H (S \ T)

lemma mem_valid : T ∈ valid F H S ↔ T ⊆ S ∧ safe F T ∧ safe H (S \ T) := by
  simp only [valid,mem_filter,mem_powerset]

lemma restriction (h : T ∈ valid F H S) (e : U ⊆ S) :
    T ∩ U ∈ valid F H U := by
  obtain ⟨_,r,b⟩ := mem_valid.mp h
  refine mem_valid.mpr ⟨inter_subset_right,smaller r inter_subset_left,smaller b ?_⟩
  intro y j
  obtain ⟨u,t⟩ := mem_sdiff.mp j
  exact mem_sdiff.mpr ⟨e u,fun a => t (mem_inter.mpr ⟨a,u⟩)⟩

def extend (F H : Finset (Finset V)) (U : Finset V) (x : V) :=
  valid F H U ∪ (valid F H U).image (insert x)

lemma from_extension (i : x ∈ S) (j : T ∈ extend F H (S.erase x) x) :
    T ⊆ S ∧ ∀ U ⊆ S.erase x, T ∩ U ∈ valid F H U := by
  rcases mem_union.mp j with g|g
  · exact ⟨(mem_valid.mp g).1.trans (erase_subset _ _),fun _ u => restriction g u⟩
  obtain ⟨A,h,rfl⟩ := mem_image.mp g
  refine ⟨insert_subset i ((mem_valid.mp h).1.trans (erase_subset _ _)),fun U u => ?_⟩
  have e : x ∉ U := fun l => notMem_erase x S (u l)
  rw [insert_inter_of_notMem e]
  exact restriction h u
#print axioms restriction
#print axioms from_extension
end RamseyGaps.Biased
