import ErdosGraph3.CubeSweepPath
import ErdosGraph3.CubePressurePair

/-!
# Side indicators for complete parallel pairs

At a lower corner record whether there is a twin to the left
or right of a given pivot. With the ordered rule, a right hit
followed by a left hit forces all four edges at that corner.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {V : Type*} [LinearOrder V] {I B C x : Finset V}
  {f : Rules V} {i j a b : V}

def offers (f : Rules V) (i : V) (B x : Finset V) :=
  ∃ k ∈ B, hitAt f i k x

def left (I : Finset V) (f : Rules V) (i : V) (x : Finset V) :=
  ind (offers f i (pre I i) x)

def right (I : Finset V) (f : Rules V) (i : V) (x : Finset V) :=
  ind (offers f i (post I i) x)

theorem offers_move (h : SideSymmetric I f) (hi : i ∈ I)
    (ha : a ∈ I) (hb : b ∈ I) (s : SameSide i a b)
    (m : b ∈ B → a ∈ B) (u : a ∉ x) (v : b ∉ x)
    (w : offers f i B (insert a x)) : offers f i B (insert b x) := by
  obtain ⟨k,hk,ni,nk,c,d⟩ := w
  have t : i ∉ insert b x := by
    simp only [mem_insert] at ni ⊢
    unfold SameSide at s
    grind
  have r : f i (insert b x) = 1 := (h i hi a ha b hb s x u v).symm.trans c
  by_cases e : k = b
  · subst k
    refine ⟨a,m hk,t,by simp_all only [mem_insert]; grind,r,?_⟩
    rw [insert_comm]
    exact d
  have g : a ∉ insert k x := by simp only [mem_insert] at nk ⊢; grind
  have y : b ∉ insert k x := by simp [v,Ne.symm e]
  refine ⟨k,hk,t,by simp only [mem_insert] at nk ⊢; grind,r,?_⟩
  rw [insert_comm,← h i hi a ha b hb s _ g y,insert_comm]
  exact d

theorem offers_fixed (h : SideSymmetric I f) (hi : i ∈ I) (t : C ⊆ I)
    (s : ∀ a ∈ C, ∀ b ∈ C, SameSide i a b)
    (m : ∀ a ∈ C, ∀ b ∈ C, b ∈ B → a ∈ B) :
    Fixed C (fun x => ind (offers f i B x)) := by
  intro x y e
  apply congrArg ind
  apply propext
  apply e
  intro a ha b hb w u v
  exact ⟨offers_move h hi (t ha) (t hb) (s a ha b hb) (m a ha b hb) u v,
    offers_move h hi (t hb) (t ha) (s b hb a ha) (m b hb a ha) v u⟩

theorem left_fixed (h : SideSymmetric I f) (hi : i ∈ I) :
    Fixed (pre I i) (left I f i) :=
  offers_fixed h hi (filter_subset _ _)
    (fun _ a _ b => .inl ⟨(mem_pre.mp a).2,(mem_pre.mp b).2⟩) (fun _ a _ _ _ => a)

theorem right_fixed (h : SideSymmetric I f) (hi : i ∈ I) :
    Fixed (pre I i) (right I f i) :=
  offers_fixed h hi (filter_subset _ _)
    (fun _ a _ b => .inl ⟨(mem_pre.mp a).2,(mem_pre.mp b).2⟩)
    (fun _ _ _ b t => ((mem_pre.mp b).2.asymm (mem_post.mp t).2).elim)

theorem right_later (h : SideSymmetric I f) (hi : i ∈ I) (t : C ⊆ post I i) :
    Fixed C (right I f i) :=
  offers_fixed h hi (t.trans (filter_subset _ _))
    (fun _ a _ b => .inr ⟨(mem_post.mp (t a)).2,(mem_post.mp (t b)).2⟩)
    (fun _ a _ _ _ => t a)

theorem paired (h : SideSymmetric I f) (hi : i ∈ I) (hj : j ∈ I) (l : i < j)
    (x : Finset V) :
    right I f i x * left I f j x ≤ ind (full f i j x) := by
  by_cases u : offers f i (post I i) x
  · by_cases v : offers f j (pre I j) x
    · have z : full f i j x := by
        obtain ⟨a,ha,ni,na,c,d⟩ := u
        obtain ⟨b,hb,nj,nb,e,g⟩ := v
        exact ⟨l,ni,nj,c,(h i hi a (mem_post.mp ha).1 j hj
          (.inr ⟨(mem_post.mp ha).2,l⟩) x na nj).symm.trans d,e,
          (h j hj b (mem_pre.mp hb).1 i hi (.inl ⟨(mem_pre.mp hb).2,l⟩) x nb ni).symm.trans g⟩
      simp [left,right,ind,u,v,z]
    rw [left,ind,if_neg v,mul_zero]
    exact ind_nn _
  rw [right,ind,if_neg u,zero_mul]
  exact ind_nn _

end Sweep

#print axioms Sweep.left_fixed
#print axioms Sweep.right_fixed
#print axioms Sweep.right_later
#print axioms Sweep.paired
end Bounds86
