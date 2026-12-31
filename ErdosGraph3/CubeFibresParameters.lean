import ErdosGraph3.CubeFibresPlane

/-!
# The base degree, loop count and order of the selected set

The first two field coordinates determine a neighbour
uniquely. Exactly one point for each such pair has a loop.
Select the triple fibres by the final coordinate.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

variable {F : Type*} [Field F] [Fintype F] {a b : Space F} {T : Finset F}

def band (T : Finset F) : Finset (Space F) := univ ×ˢ (univ ×ˢ T)

omit [Field F] in
lemma mem_band : a ∈ band T ↔ a.2.2 ∈ T := by simp [band]

omit [Field F] in
lemma band_order (T : Finset F) :
    #(band T) = #T*(Fintype.card F)^3 := by
  simp only [band,card_product,card_univ,Fintype.card_prod]
  ring

lemma order (F : Type*) [Fintype F] :
    Fintype.card (Space F) = (Fintype.card F)^4 := by
  simp only [Space,Fintype.card_prod]
  ring

omit [Fintype F] in
lemma diagonal (two : (2:F) ≠ 0) : incident a a ↔ a.2 = (form a.1 a.1/2,0) := by
  simp only [incident,sub_self,norm,Prod.fst_zero,Prod.snd_zero,
    zero_pow (by decide : 2 ≠ 0),add_zero]
  simp only [← two_mul,mul_eq_zero,two,false_or]
  rw [Prod.ext_iff,eq_div_iff two,mul_comm]

theorem loop_count (two : (2:F) ≠ 0) :
    loops (incident (F := F)) = (Fintype.card F)^2 := by
  unfold loops mark
  rw [← card_filter,sq,← Fintype.card_prod,← card_univ]
  apply card_bij (fun x _ => x.1)
  · exact fun _ _ => mem_univ _
  · intro x p y q s
    have u := (diagonal two).mp (mem_filter.mp p).2
    have v := (diagonal two).mp (mem_filter.mp q).2
    rw [s] at u
    exact Prod.ext s (u.trans v.symm)
  exact fun x _ => ⟨(x,form x x/2,0),mem_filter.mpr ⟨mem_univ _,(diagonal two).mpr rfl⟩,rfl⟩

omit [Fintype F] in
lemma step (a : Space F) (x : F × F) :
    incident a (x,form a.1 x - a.2.1,norm (a.1-x) - a.2.2) := by
  simp [incident]

theorem regular (a : Space F) : count incident a = (Fintype.card F)^2 := by
  unfold count mark
  rw [← card_filter,sq,← Fintype.card_prod,← card_univ]
  apply card_bij (fun x _ => x.1)
  · exact fun _ _ => mem_univ _
  · exact fun _ p _ q => fix_first (mirror (mem_filter.mp p).2) (mirror (mem_filter.mp q).2)
  exact fun x _ => ⟨_,mem_filter.mpr ⟨mem_univ _,step a x⟩,rfl⟩

lemma no_loop (two : (2:F) ≠ 0) (t : 0 ∉ T) (a : Space F) (h : a ∈ band T) :
    ¬incident a a := by
  intro e
  have u : a.2.2 = 0 := congrArg Prod.snd ((diagonal two).mp e)
  exact t (u ▸ mem_band.mp h)

#print axioms band_order
#print axioms order
#print axioms loop_count
#print axioms regular
#print axioms no_loop
end Bounds576
