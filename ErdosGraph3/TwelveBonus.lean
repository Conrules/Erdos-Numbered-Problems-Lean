import ErdosGraph3.TwelveOutside
import ErdosGraph3.TwelveForget

/-!
# Distinct vertex sets through the extra vertex

All remaining rows have distinct types, as do all columns.
The exceptional vertex is the only one outside the core.
Consequently every labelling selected by the fixed completion
gives a different pair of vertex sets.
-/

noncomputable section
namespace Bounds811.Twelve
open Finset
open scoped Classical
variable {V : Type*} [Fintype V] {c : V → V → I} {U : I → Finset V}
variable {d s e q k : ℕ}

variable {x : V} {u v : J → I}

theorem shape_special (h : Core c U s e) (hx : x ∉ union U)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Set.InjOn shape (special c U x u v : Set (Lab V)) := by
  obtain ⟨τ,ht⟩ := h.label
  intro z hz w hw he
  obtain ⟨hz₀,hz₁,hz₂⟩ := (mem_filter.mp hz).2
  obtain ⟨hw₀,hw₁,hw₂⟩ := (mem_filter.mp hw).2
  apply Prod.ext
  · funext i
    induction i using Fin.cases with
    | zero => exact hz₀.trans hw₀.symm
    | succ i =>
      have hi : z.1 i.succ ∈ (shape w).1 := by
        rw [← he]
        exact mem_image_of_mem _ (mem_univ _)
      obtain ⟨j,_,hj⟩ := mem_image.mp hi
      induction j using Fin.cases with
      | zero =>
        have h₀ := inside (hz₁ i)
        rw [← hj,hw₀] at h₀
        exact (hx h₀).elim
      | succ j =>
        have e : u j = u i := (ht _ _ (hw₁ j)).symm.trans
          ((congrArg τ hj).trans (ht _ _ (hz₁ i)))
        rw [hu e] at hj
        exact hj.symm
  · funext i
    have hi : z.2 i ∈ (shape w).2 := by
      rw [← he]
      exact mem_image_of_mem _ (mem_univ _)
    obtain ⟨j,_,hj⟩ := mem_image.mp hi
    have e : v j = v i := (ht _ _ (hw₂ j)).symm.trans
      ((congrArg τ hj).trans (ht _ _ (hz₂ i)))
    rw [hv e] at hj
    exact hj.symm

theorem Core.bonus (h : Core c U s e) (hc : Balanced c d) (hx : x ∉ union U)
    (hr : Rich (profile c U x) q) (hk : k+3*e ≤ s) :
    #(copies c (union U)) + 144*(q^3*k^3) ≤ labelled c := by
  obtain ⟨u,v,hu,hv,hm⟩ := h.special_count hc hr hk
  let S := (special c U x u v).image shape
  let T := {z ∈ copies c univ | shape z ∈ S}
  have hs : q^3*k^3 ≤ #S := by
    unfold S
    rw [card_image_of_injOn (shape_special h hx hu hv)]
    exact hm
  have hT : 144*#S = #T := by
    have hp (p) (h₁ : p ∈ S) : #(fibre (copies c univ) shape p) = 144 := by
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h₁
      exact labels_per_shape (mem_image_of_mem _ (mem_filter.mp hz).1)
    have he := sum_congr rfl hp
    unfold fibre at he
    rw [sum_card_fiberwise_eq_card_filter,sum_const,smul_eq_mul,mul_comm] at he
    exact he.symm
  have disj : Disjoint (copies c (union U)) T := by
    apply disjoint_left.mpr
    intro z hz hw
    have := mem_filter.mp hw
    obtain ⟨w,hw',he⟩ := mem_image.mp this.2
    have hm' : x ∈ (shape z).1 := by
      rw [← he]
      exact mem_image.mpr ⟨0,mem_univ _,(mem_filter.mp hw').2.1⟩
    obtain ⟨i,_,hi⟩ := mem_image.mp hm'
    exact hx (hi ▸ (in_copies.mp hz).2.1 i)
  refine le_trans (Nat.add_le_add_left ((Nat.mul_le_mul_left 144 hs).trans hT.le) _) ?_
  rw [← card_union_of_disjoint disj]
  apply card_le_card
  apply union_subset _ (filter_subset _ _)
  exact fun z hz => in_copies.mpr ⟨(in_copies.mp hz).1,fun _ => mem_univ _,fun _ => mem_univ _⟩

#print axioms Core.bonus
end Bounds811.Twelve
