import ErdosGraph3.ShadowUniformBase
import ErdosGraph3.ShadowEnergyBase

/-!
# Constructing the shadow graph and its sets of completions

For a covered pair the set of completions is the unique
edge containing that pair with the two given vertices
removed.
-/

noncomputable section
namespace Bounds1178.Blocks
open Finset SimpleGraph Bounds810 Filter
open scoped Classical

variable {V : Type*} {H F : Finset (Finset V)} {h n : ℕ}
  {e f g j D : Finset V} {i x y z u v w : V} {ε : ℝ}

def graph (H : Finset (Finset V)) : SimpleGraph V where
  Adj i x := i ≠ x ∧ ∃ e ∈ H, i ∈ e ∧ x ∈ e
  symm := ⟨by
    rintro i x ⟨d,e,p,t,s⟩
    exact ⟨d.symm,e,p,s,t⟩⟩
  loopless := ⟨fun _ a => a.1 rfl⟩

def block (H : Finset (Finset V)) (i x : V) :=
  (H.biUnion id).filter fun y => i ≠ x ∧ i ≠ y ∧ x ≠ y ∧
    ∃ e ∈ H, i ∈ e ∧ x ∈ e ∧ y ∈ e

lemma mem_block : y ∈ block H i x ↔ i ≠ x ∧ i ≠ y ∧ x ≠ y ∧
    ∃ e ∈ H, i ∈ e ∧ x ∈ e ∧ y ∈ e := by
  refine ⟨fun a => (mem_filter.mp a).2,fun a => mem_filter.mpr ⟨?_,a⟩⟩
  obtain ⟨e,p,_,_,s⟩ := a.2.2.2
  exact mem_biUnion.mpr ⟨e,p,s⟩

lemma swap (H : Finset (Finset V)) (i x : V) : block H i x = block H x i := by
  ext y
  rw [mem_block,mem_block]
  grind

lemma rotate (H : Finset (Finset V)) (i x y : V) :
    y ∈ block H i x ↔ x ∈ block H i y := by
  rw [mem_block,mem_block]
  grind

lemma block_eq (a : Shape H h) (k : Linear H h) (p : e ∈ H) (s : i ∈ e) (t : x ∈ e)
    (d : i ≠ x) : block H i x = e \ {i,x} := by
  ext y
  rw [mem_block]
  simp only [Finset.mem_sdiff,mem_insert,mem_singleton]
  constructor
  · rintro ⟨_,u,v,f,q,g,w,b⟩
    have l := k.unique a p q s t g w d
    exact ⟨l.symm ▸ b,by grind⟩
  · rintro ⟨b,c⟩
    exact ⟨d,by grind,by grind,e,p,s,t,b⟩

lemma block_size (a : Shape H h) (k : Linear H h) (i x : V) :
    Energy.mass (block H i x) = h * unitAt (graph H).Adj i x := by
  by_cases d : (graph H).Adj i x
  · rw [unitAt,if_pos d,mul_one]
    obtain ⟨r,e,p,s,t⟩ := d
    rw [block_eq a k p s t r]
    have f : ({i,x} : Finset V) ⊆ e := by
      intro y b
      rcases mem_insert.mp b with rfl | m
      · exact s
      rw [mem_singleton.mp m]
      exact t
    have u := card_sdiff_add_card_eq_card f
    rw [a.size p,card_pair r] at u
    exact_mod_cast (show #(e \ {i,x}) = h by omega)
  have b : block H i x = ∅ := by
    refine eq_empty_of_forall_notMem fun y v => ?_
    obtain ⟨p,_,_,e,q,s,t,_⟩ := mem_block.mp v
    exact d ⟨p,e,q,s,t⟩
  rw [unitAt,if_neg d,b,mul_zero]
  simp [Energy.mass]

#print axioms mem_block
#print axioms swap
#print axioms rotate
#print axioms block_eq
#print axioms block_size
end Bounds1178.Blocks
