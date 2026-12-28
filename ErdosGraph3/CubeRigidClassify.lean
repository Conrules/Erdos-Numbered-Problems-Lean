import ErdosGraph3.CubeRigidBlocks

/-!
# Classifying the saturated local rules

One incident live direction determines a labeling of the
coordinates. The continuation theorem then extends the
resulting three-bit model to the whole cube.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Rigid

variable {n d : ℕ} {f g : Rules (Fin n)} {i j k : Fin n} {x : Finset (Fin n)}

open Bounds86.Dense
variable {a : Fin n → Fin 4}

def colors (f : Rules (Fin n)) (i j : Fin n) : Fin 4 :=
  if j ∈ lost f ∅ then 0 else if j ∈ out f ∅ i then 3 else if j ∈ back f ∅ i then 2 else 1

theorem colors_blocks (h : Law f) (t : i ∈ live f ∅) :
    block (colors f i) 0 = lost f ∅ ∧ block (colors f i) 3 = out f ∅ i ∧
    block (colors f i) 2 = back f ∅ i ∧ block (colors f i) 1 = third f ∅ i := by
  have all (j : Fin n) : (colors f i j = 0 ↔ j ∈ lost f ∅) ∧
      (colors f i j = 3 ↔ j ∈ out f ∅ i) ∧
      (colors f i j = 2 ↔ j ∈ back f ∅ i) ∧ (colors f i j = 1 ↔ j ∈ third f ∅ i) := by
    have a : j ∈ out f ∅ i → j ∈ live f ∅ := fun z => h.inside t z
    have b : j ∈ back f ∅ i → j ∈ live f ∅ := fun z => (mem_in.mp z).1
    have c : j ∈ out f ∅ i → j ∉ back f ∅ i := fun z e => h.arrow t z (mem_in.mp e).2
    have eq : j ∉ live f ∅ ↔ j ∈ lost f ∅ := inactive
    rw [third,mem_rest,colors]
    split_ifs <;> grind
  exact ⟨Finset.ext fun j => mem_block.trans (all j).1,
    Finset.ext fun j => mem_block.trans (all j).2.1,
    Finset.ext fun j => mem_block.trans (all j).2.2.1,
    Finset.ext fun j => mem_block.trans (all j).2.2.2⟩

theorem colors_equal (h : PackedLaw d f) (t : i ∈ live f ∅) : EqualBlocks d (colors f i) := by
  obtain ⟨w,x,y,z⟩ := colors_blocks h.toLaw t
  intro k
  rcases (show ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by decide) k with rfl|rfl|rfl|rfl
  · rw [w,(h.four t).2]
  · rw [z,h.third_card t]
  · rw [y,h.back_card t]
  rw [x,h.out_card t]

theorem colors_agree (h : PackedLaw d f) (t : i ∈ live f ∅) : Agree f (code (colors f i)) ∅ := by
  obtain ⟨w,x,y,z⟩ := colors_blocks h.toLaw t
  refine ⟨by rw [code_origin,w],?_⟩
  intro j
  rw [code_near]
  obtain ⟨p,q,r,s⟩ := cycle_values
  rcases (show ∀ u : Fin 4, u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 by decide) (colors f i j)
    with e|e|e|e
  · rw [e,p,w]
    exact h.toLaw.frozen (w ▸ mem_block.mpr e)
  · rw [e,q,x]
    exact h.parallel t (z ▸ mem_block.mpr e)
  · rw [e,r,z]
    exact h.precede t (y ▸ mem_block.mpr e)
  rw [e,s,y]
  exact h.follow t (x ▸ mem_block.mpr e)

theorem PackedLaw.classify (h : PackedLaw d f) (p : ∃ i x, f i x = 1) :
    n = 4*d ∧ ∃ a : Fin n → Fin 4, EqualBlocks d a ∧ f = code a := by
  obtain ⟨i,t⟩ := at_empty h.toLaw p
  have b := colors_equal h t
  have e := (h.four t).1
  exact ⟨e,colors f i,b,determine h (code_packed b h.pos e) (colors_agree h t)⟩

end Rigid

#print axioms Rigid.colors_blocks
#print axioms Rigid.colors_agree
#print axioms Rigid.PackedLaw.classify
end Bounds86
