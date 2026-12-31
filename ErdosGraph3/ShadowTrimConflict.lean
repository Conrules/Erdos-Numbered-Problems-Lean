import ErdosGraph3.ShadowTrimPadding

/-!
# The cost of a multiple intersection

Join two distinct hyperedges when they meet in at least two
vertices. Each neighbour of e contributes its intersection
size minus one to the deficit of the closed star of e.
-/

noncomputable section
namespace Bounds1178.Trim
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Cliques
open scoped Classical

variable {V : Type} {H E F : Finset (Finset V)} {h k κ n r a b d : ℕ}
  {e f g j D : Finset V} {i x y z u v : V} {p q : V × V}
  {ε δ : ℝ}

def excess (e f : Finset V) := #(e ∩ f) - 1

def rivals (H : Finset (Finset V)) (e : Finset V) :=
  H.filter (fun f => e ≠ f ∧ 2 ≤ #(e ∩ f))

def star (H : Finset (Finset V)) (e : Finset V) := insert e (rivals H e)

def load (H : Finset (Finset V)) (e : Finset V) :=
  ∑ f ∈ rivals H e, excess e f

lemma mem_rivals : f ∈ rivals H e ↔ f ∈ H ∧ e ≠ f ∧ 2 ≤ #(e ∩ f) := mem_filter

lemma mem_star (q : e ∈ star H f) (r : f ∈ H) : f ∈ star H e := by
  rcases mem_insert.mp q with t|t
  · subst f
    exact mem_insert_self _ _
  · obtain ⟨_,d,w⟩ := mem_rivals.mp t
    exact mem_insert_of_mem (mem_rivals.mpr ⟨r,d.symm,by rwa [inter_comm]⟩)

lemma star_subset (p : e ∈ H) : star H e ⊆ H :=
  insert_subset p (filter_subset _ _)

lemma rivals_mono (p : E ⊆ H) : rivals E e ⊆ rivals H e := by
  intro f m
  have u := mem_rivals.mp m
  exact mem_rivals.mpr ⟨p u.1,u.2⟩

lemma load_mono (e : Finset V) (p : E ⊆ H) : load E e ≤ load H e :=
  sum_le_sum_of_subset (rivals_mono p)

lemma ext_card (b : F ⊆ rivals H e) : #(insert e F) = #F+1 :=
  card_insert_of_notMem (fun m => (mem_rivals.mp (b m)).2.1 rfl)

lemma ext_weight (b : F ⊆ rivals H e) : #F ≤ ∑ f ∈ F, excess e f := by
  calc
    #F = ∑ _f ∈ F, (1:ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro f m
      have := (mem_rivals.mp (b m)).2.2
      unfold excess
      omega

lemma ext_union (s : Shape H h) (p : e ∈ H) (b : F ⊆ rivals H e) :
    #((insert e F).biUnion id) + (∑ f ∈ F, excess e f) ≤ (#F+1)*(h+1)+1 := by
  have t : #(e ∪ F.biUnion id) + (∑ f ∈ F, excess e f) ≤ (#F+1)*(h+1)+1 := by
    induction F using Finset.induction_on with
    | empty => simp [s.size p]
    | @insert f F m ih =>
      have q := ih (fun _ u => b (mem_insert_of_mem u))
      obtain ⟨g,_,w⟩ := mem_rivals.mp (b (mem_insert_self f F))
      have d := card_union_add_card_inter (e ∪ F.biUnion id) f
      rw [s.size g] at d
      have r := card_le_card (show e ∩ f ⊆ (e ∪ F.biUnion id) ∩ f from
        inter_subset_inter subset_union_left (Subset.refl _))
      rw [biUnion_insert,id_eq,union_comm f,← union_assoc, sum_insert m,
        card_insert_of_notMem m, Nat.add_mul (#F+1),one_mul]
      unfold excess at *
      omega
  simpa only [biUnion_insert,id_eq] using t

#print axioms mem_star
#print axioms load_mono
#print axioms ext_weight
#print axioms ext_union
end Bounds1178.Trim
