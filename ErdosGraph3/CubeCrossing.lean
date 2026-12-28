import ErdosGraph3.CubeBridge

/-!
# Two costs that occur at most once per word

FirstHit is the first right hit before the cut. SplitAt records
different decisions on left and right predecessor words. If the
right predecessor is required to use the next coordinate, then
SplitAt can happen at most once.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I : Finset V} {i j a b : V} {x : Finset V}
  {f : Rules V}

def FirstHit (I : Finset V) (f : Rules V) (i : V) (x : Finset V) :=
  ¬ Seen I f i x ∧ ∃ a ∈ post I i, hitAt f i a x

def SplitAt (I : Finset V) (f : Rules V) (i b : V) (x : Finset V) :=
  i ∉ x ∧ b ∈ x ∧ ∃ a ∈ pre I i, a ∈ x ∧
    ¬ (Seen I f i (x.erase a) ↔ Seen I f i (x.erase b))

def Crossing (I : Finset V) (f : Rules V) (i : V) (x : Finset V) :=
  ∃ b ∈ post I i, (∀ j ∈ post I i, b ≤ j) ∧ SplitAt I f i b x

theorem first_unique (h : SideSymmetric I f) (hi : i ∈ I) (hj : j ∈ I)
    (lt : i < j) (l : FirstHit I f i x) (r : FirstHit I f j x) : False := by
  obtain ⟨_,a,ha,ni,na,p,q⟩ := l
  obtain ⟨w,b,_,nj,_⟩ := r
  have e := mem_post.mp ha
  have z := h i hi a e.1 j hj (.inr ⟨e.2,lt⟩) x na nj
  exact w ⟨x,Orbit.refl _ _,i,mem_pre.mpr ⟨hi,lt⟩,ni,p,z.symm.trans q⟩

theorem split_test (u : b ∈ post I i) (s : SplitAt I f i b x) :
    (∃ a ∈ I, a ∈ x ∧ Seen I f i (x.erase a)) ∧
    (∃ a ∈ I, a ∈ x ∧ ¬Seen I f i (x.erase a)) := by
  obtain ⟨_,bx,a,ha,ax,q⟩ := s
  have l := (mem_pre.mp ha).1
  have r := (mem_post.mp u).1
  by_cases t : Seen I f i (x.erase a)
  · exact ⟨⟨a,l,ax,t⟩,b,r,bx,fun h => q (iff_of_true t h)⟩
  · have v : Seen I f i (x.erase b) := by
      by_contra m
      exact q (iff_of_false t m)
    exact ⟨⟨b,r,bx,v⟩,a,l,ax,t⟩

theorem crossing_unique (h : SideSymmetric I f) (hi : i ∈ I) (hj : j ∈ I)
    (lt : i < j) (l : Crossing I f i x) (r : Crossing I f j x) : False := by
  obtain ⟨c,ic,m,v⟩ := l
  obtain ⟨d,jd,_,w⟩ := r
  have cj : c < j := lt_of_le_of_ne (m j (mem_post.mpr ⟨hj,lt⟩))
    (fun e => w.1 (e ▸ v.2.1))
  obtain ⟨a,ha,ax,t⟩ := (split_test ic v).1
  obtain ⟨b,hb,bx,u⟩ := (split_test jd w).2
  exact u (Seen.bridge h hi hj lt v.1 w.1 ic (mem_pre.mpr ⟨(mem_post.mp ic).1,cj⟩)
    v.2.1 ha ax hb bx t)

variable [Fintype V]

theorem unique_mean (I : Finset V) (p : V → Finset V → Prop)
    (h : ∀ {x : Finset V} {i j : V}, i ∈ I → j ∈ I → i < j → p i x → p j x → False) :
    (∑ i ∈ I, (uniform V).E (fun x => ind (p i x))) ≤ 1 := by
  rw [← mean_sum I (fun i x => ind (p i x))]
  apply (uniform V).le
  intro x
  by_cases t : ∃ i ∈ I, p i x
  · obtain ⟨i,hi,z⟩ := t
    rw [sum_eq_single_of_mem i hi]
    · exact ind_le _
    intro j hj ne
    apply if_neg
    intro w
    rcases ne.lt_or_gt with l|l
    · exact h hj hi l w z
    · exact h hi hj l z w
  · have e (i : V) (hi : i ∈ I) : ind (p i x) = 0 := if_neg (fun w => t ⟨i,hi,w⟩)
    rw [sum_eq_zero e]
    exact zero_le_one

theorem first_sum (h : SideSymmetric I f) :
    (∑ i ∈ I, (uniform V).E (fun x => ind (FirstHit I f i x))) ≤ 1 :=
  unique_mean I _ (first_unique h)

theorem crossing_sum (h : SideSymmetric I f) :
    (∑ i ∈ I, (uniform V).E (fun x => ind (Crossing I f i x))) ≤ 1 :=
  unique_mean I _ (crossing_unique h)

#print axioms first_sum
#print axioms crossing_sum
end Bounds86
