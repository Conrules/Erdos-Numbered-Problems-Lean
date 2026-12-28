import ErdosGraph3.CubeCrossing

/-!
# Charging any right deletion to the immediate successor

Exchange a chosen right bit with the very first right bit. When
both are present the erasures give equivalent tests. Otherwise
two toggles provide a measure-preserving injection into the
complementary branch of the successor event.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {i a b c : V} {x : Finset V}
  {f : Rules V}

theorem SplitAt.present (h : SideSymmetric I f) (hi : i ∈ I)
    (hb : b ∈ post I i) (hc : c ∈ post I i) (u : SplitAt I f i b x) (v : c ∈ x) :
    SplitAt I f i c x := by
  obtain ⟨ni,bx,a,ha,ax,t⟩ := u
  exact ⟨ni,v,a,ha,ax,fun w => t (w.trans
    (Seen.post_iff h hi (Orbit.erase_pair hc hb v bx)))⟩

theorem SplitAt.absent (h : SideSymmetric I f) (hi : i ∈ I)
    (hb : b ∈ post I i) (hc : c ∈ post I i) (u : SplitAt I f i b x) (v : c ∉ x) :
    SplitAt I f i c (toggle c (toggle b x)) ∧ b ∉ toggle c (toggle b x) := by
  obtain ⟨ni,bx,a,ha,ax,t⟩ := u
  have ai := (mem_pre.mp ha).2
  have ic := (mem_post.mp hc).2
  have ac := ai.trans ic
  have ab := ai.trans (mem_post.mp hb).2
  have bc : b ≠ c := fun w => v (w ▸ bx)
  have cn : c ∉ x.erase b := by simp [v]
  simp only [toggle,if_pos bx,if_neg cn]
  refine ⟨⟨by simp [ic.ne,ni],mem_insert_self _ _,a,ha,by simp [ax,ab.ne],?_⟩,by simp [bc]⟩
  rw [erase_insert cn,erase_insert_of_ne ac.ne']
  have e := Seen.post_iff h hi (Orbit.swap hb hc (x := (x.erase b).erase a)
    (by simp) (by simp [v]))
  have z : insert b ((x.erase b).erase a) = x.erase a := by
    rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨ab.ne',bx⟩)]
  rw [z] at e
  exact fun w => t (e.trans w)

variable [Fintype V]

theorem split_charge (h : SideSymmetric I f) (hi : i ∈ I)
    (hb : b ∈ post I i) (hc : c ∈ post I i) :
    (uniform V).E (fun x => ind (SplitAt I f i b x)) ≤
    (uniform V).E (fun x => ind (SplitAt I f i c x)) := by
  let p (x : Finset V) := ind (SplitAt I f i c x ∧ b ∈ x)
  let q (x : Finset V) := ind (SplitAt I f i c x ∧ b ∉ x)
  have e (x : Finset V) : ind (SplitAt I f i b x) ≤ p x + q (toggle c (toggle b x)) := by
    by_cases u : SplitAt I f i b x
    · rw [ind,if_pos u]
      by_cases v : c ∈ x
      · have m : p x = 1 := if_pos ⟨u.present h hi hb hc v,u.2.1⟩
        rw [m]
        exact le_add_of_nonneg_right (ind_nn _)
      · have m : q (toggle c (toggle b x)) = 1 := if_pos (u.absent h hi hb hc v)
        rw [m]
        exact le_add_of_nonneg_left (ind_nn _)
    · rw [ind,if_neg u]
      exact add_nonneg (ind_nn _) (ind_nn _)
  have t := (uniform V).mono e
  rw [(uniform V).add,mean_toggle b (fun x => q (toggle c x)),mean_toggle,
    ← (uniform V).add] at t
  refine t.trans_eq ((uniform V).congr ?_)
  intro x
  by_cases w : b ∈ x <;> simp [p,q,ind,w]

theorem split_mean (h : SideSymmetric I f) (hi : i ∈ I) (hb : b ∈ post I i) :
    (uniform V).E (fun x => ind (SplitAt I f i b x)) ≤
      (uniform V).E (fun x => ind (Crossing I f i x)) := by
  have ne : (post I i).Nonempty := ⟨b,hb⟩
  have hc := min'_mem (post I i) ne
  apply (split_charge h hi hb hc).trans
  apply (uniform V).mono
  intro x
  by_cases u : SplitAt I f i ((post I i).min' ne) x
  · have v : Crossing I f i x := ⟨_,hc,fun j hj => min'_le _ j hj,u⟩
    simp [ind,u,v]
  · rw [ind,if_neg u]
    exact ind_nn _

#print axioms split_charge
#print axioms split_mean
end Bounds86
