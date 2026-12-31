import ErdosGraph3.CubeFibresParameters

/-!
# Induced degree inside a union of levels

For each selected vertex the opposite level contributes
one neighbour. Each further level contributes q+1.
Thus a band of t nonzero levels closed under negation
has internal degree t(q+1)−q. This is less than the
random expectation tq for the same proportion.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] {a b : Space F} {T : Finset F}

def neighbours (a : Space F) (T : Finset F) := (band T).filter (incident a)

lemma fibre (a : Space F) {t : F} (h : t ∈ T) :
    #((neighbours a T).filter (fun b => b.2.2 = t)) = #(circle (a.2.2+t)) := by
  apply card_bij (fun b _ => a.1-b.1)
  · intro b hb
    obtain ⟨w,u⟩ := mem_filter.mp hb
    have z := (mem_filter.mp w).2.2
    rw [u] at z
    exact on_circle.mpr z.symm
  · intro b hb c hc e
    exact fix_first (mirror (mem_filter.mp (mem_filter.mp hb).1).2)
      (mirror (mem_filter.mp (mem_filter.mp hc).1).2) (sub_right_inj.mp e)
  intro x hx
  let v := a.1-x
  have i : a.1-v = x := sub_sub_cancel _ _
  have j : norm (a.1-v) - a.2.2 = t := by rw [i,on_circle.mp hx,add_sub_cancel_left]
  have g : (v,form a.1 v - a.2.1,norm (a.1-v) - a.2.2) ∈ band T := by
    rw [mem_band]
    exact j.symm ▸ h
  exact ⟨_,mem_filter.mpr ⟨mem_filter.mpr ⟨g,step a v⟩,j⟩,i⟩

lemma inside (a : Space F) (T : Finset F) :
    (∑ j : band T, mark incident a j.val) = ∑ t ∈ T, #(circle (a.2.2+t)) := by
  have s : ∑ j : band T, mark incident a j.val = #(neighbours a T) := by
    rw [neighbours,card_filter]
    exact sum_attach (band T) (mark incident a)
  rw [s]
  have h : ((neighbours a T : Finset _) : Set (Space F)).MapsTo (fun x => x.2.2) T :=
    fun _ r => mem_band.mp (mem_filter.mp r).1
  rw [card_eq_sum_card_fiberwise h]
  exact sum_congr rfl fun _ ht => fibre a ht

lemma selected (ns : ¬ IsSquare (-1:F))
    (rep : ∀ t : F, ∃ a b, a^2+b^2 = t) (cl : ∀ t ∈ T, -t ∈ T) (a : band T) :
    (∑ j : band T, mark incident a.val j.val) + Fintype.card F =
      #T*(Fintype.card F+1) := by
  have h := cl _ (mem_band.mp a.property)
  rw [inside,← sum_erase_add _ _ h,add_neg_cancel,circle_origin ns]
  have e (t : F) (ht : t ∈ T.erase (-a.val.2.2)) :
      #(circle (a.val.2.2+t)) = Fintype.card F+1 := by
    apply circle_size ns rep
    exact fun u => (mem_erase.mp ht).1 (eq_neg_of_add_eq_zero_left ((add_comm ..).trans u))
  rw [sum_const_nat e,← card_erase_add_one h]
  ring

#print axioms fibre
#print axioms inside
#print axioms selected
end Bounds576
