import ErdosGraph3.CubeFreeze
import ErdosGraph3.CubeColor

/-!
# Lowering the symmetry threshold by one

Thin a set of candidate directions by the color of each (k+2)-set.
On the resulting set, all restricted rules are symmetric in their
coefficient layers above k. At order k+1 the term from the empty
exterior subset is controlled by the color. Every other term is
already controlled by the previous symmetry threshold. The same
thinned set works simultaneously for every exterior assignment.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] {I J : Finset V} {a : Rules V} {k : ℕ}

theorem top_swap {z : Palette (k+2)} (h : MonoOn (k+2) (color (k+2) a) J z)
    {i u v : V} (hi : i ∈ J) (hu : u ∈ J) (hv : v ∈ J) (g : SameSide i u v)
    {s : Finset V} (hs : s ⊆ J) (ni : i ∉ s) (nu : u ∉ s) (nv : v ∉ s)
    (c : s.card = k) :
    a i (insert u s) = a i (insert v s) := by
  have m : i ∉ insert u s := by simp [ni,g.ne.1.symm]
  have n : i ∉ insert v s := by simp [ni,g.ne.2.symm]
  have t : (insert i (insert u s)).card = k+2 := by
    rw [card_insert_of_notMem m,card_insert_of_notMem nu,c]
  have r : (insert i (insert v s)).card = k+2 := by
    rw [card_insert_of_notMem n,card_insert_of_notMem nv,c]
  have e : pos (insert i (insert u s)) i = pos (insert i (insert v s)) i := by
    rw [pos_add m,pos_add n,pos_add nu,pos_add nv]
    rcases g with ⟨p,q⟩|⟨p,q⟩
    · simp [p,q]
    · simp [p.not_gt,q.not_gt]
  have w := color_pair a (mem_insert_self i (insert u s)) (mem_insert_self i (insert v s)) t e
    ((h _ (insert_subset hi (insert_subset hu hs)) t).trans
      (h _ (insert_subset hi (insert_subset hv hs)) r).symm)
  rwa [erase_insert m,erase_insert n] at w

theorem descend {z : Palette (k+2)} (h : Level (k+1) I a) (b : J ⊆ I)
    (mono : MonoOn (k+2) (color (k+2) a) J z) (x : Finset V) :
    Level k J (face I J x a) := by
  intro i hi u hu v hv g s hs ni nu nv c
  unfold face freeze
  refine sum_congr rfl ?_
  intro t ht
  rw [insert_union,insert_union]
  have ht' := mem_powerset.mp ht
  have d : Disjoint J t := (exterior_disjoint I J x).mono_right ht'
  have it := ht'.trans (exterior_sub I J x)
  have ih := h i (b hi) u (b hu) v (b hv) g (s ∪ t)
    (union_subset (hs.trans b) it)
    (by simp [ni,disjoint_left.mp d hi]) (by simp [nu,disjoint_left.mp d hu])
    (by simp [nv,disjoint_left.mp d hv])
  by_cases m : k+1 ≤ (s ∪ t).card
  · exact ih m
  · have f := card_union_of_disjoint (d.mono_left hs)
    have e : t = ∅ := card_eq_zero.mp (by omega)
    rw [e,union_empty]
    exact top_swap mono hi hu hv g hs ni nu nv (by omega)

def needed (k m : ℕ) := cost (Fintype.card (Palette (k+2))) (k+2) m

theorem descent_set (h : Level (k+1) I a)
    (b : J ⊆ I) {m : ℕ} (l : needed k m ≤ J.card) :
    ∃ U ⊆ J, m ≤ U.card ∧ ∀ x, Level k U (face I U x a) := by
  obtain ⟨U,u,w,_,e⟩ := finite_ramsey (k+2) m J l (color (k+2) a)
  exact ⟨U,u,w,descend h (u.trans b) e⟩

#print axioms top_swap
#print axioms descend
#print axioms descent_set
end Bounds86
