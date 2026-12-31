import ErdosGraph3.ConfigSampleBES

/-!
# Links of configuration-free systems

Keeping the same ambient vertex type makes the deleted vertex
isolated. For each vertex a link reduces both the uniformity
and the forbidden order by one.
-/

noncomputable section
namespace Bounds1157.Links
open Finset Filter Bounds1157.Sample Bounds1178.Single
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}


abbrev incident (H : Finset (Finset V)) (x : V) := H.filter (x ∈ ·)

def link (H : Finset (Finset V)) (x : V) := (incident H x).image (·.erase x)

lemma erase_card (q : ∀ e ∈ G, x ∈ e) : #(G.image (·.erase x)) = #G := by
  apply card_image_of_injOn
  intro e p f b i
  change e.erase x = f.erase x at i
  rw [← insert_erase (q e p),i,insert_erase (q f b)]

lemma link_card (H : Finset (Finset V)) (x : V) :
    #(link H x) = #(incident H x) :=
  erase_card fun _ i => (mem_filter.mp i).2

lemma link_uniform (w : Uniform H (r+1)) (x : V) : Uniform (link H x) r := by
  intro e p
  obtain ⟨f,i,rfl⟩ := mem_image.mp p
  obtain ⟨b,m⟩ := mem_filter.mp i
  rw [card_erase_of_mem m,w b,Nat.add_sub_cancel]

theorem link_avoid (w : Avoid H (v+1) s) (x : V) : Avoid (link H x) v s := by
  intro F b c
  obtain ⟨G,p,rfl⟩ := subset_image_iff.mp b
  rw [erase_card (fun _ j => (mem_filter.mp (p j)).2)] at c
  have l : ground G ⊆ insert x (ground (G.image (·.erase x))) := by
    intro y i
    obtain ⟨e,m,d⟩ := mem_biUnion.mp i
    by_cases h : y = x
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert.mpr (.inr (member (mem_image_of_mem _ m) (mem_erase.mpr ⟨h,d⟩)))
  have t := w (p.trans (filter_subset _ _)) c
  have i := (card_le_card l).trans (card_insert_le ..)
  omega

#print axioms link_card
#print axioms link_uniform
#print axioms link_avoid
end Bounds1157.Links
