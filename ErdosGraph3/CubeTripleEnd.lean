import ErdosGraph3.CubeRamsey
import Mathlib.Data.Fintype.Pi

/-!
# An end-homogeneous sequence for a coloring of increasing triples

The reservoir loses a factor of at most q^s+1 per additional
point, where q is the number of colors and s the intended length.
Only colors on triples whose first two elements are chosen need
to be fixed before the next step.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Triples

variable {V C : Type*} [LinearOrder V] [Fintype C] [Nonempty C]
  {P T I : Finset V} {s r : ℕ}

def base (q s : ℕ) := q^s + 1

def EndStable (f : V → V → V → C) (P T : Finset V) :=
  ∀ a ∈ P, ∀ b ∈ P, a < b →
    ∀ c ∈ P ∪ T, ∀ d ∈ P ∪ T, b < c → b < d → f a b c = f a b d

theorem reserve_next (f : V → V → V → C) (h : P.card ≤ s)
    (l : (Fintype.card C)^s * r + 1 ≤ T.card) (i : V) :
    ∃ U ⊆ T.erase i, r ≤ U.card ∧
      ∀ c ∈ U, ∀ d ∈ U, ∀ a ∈ P, f a i c = f a i d := by
  let g (c : V) (a : P) := f a.val i c
  rcases Nat.eq_zero_or_pos r with z|t
  · exact ⟨∅,empty_subset _,by simp [z]⟩
  have num : (univ : Finset (P → C)).card * (r-1) < (T.erase i).card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_coe]
    have b := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (Fintype.card_pos (α := C)) h)
    have a := Nat.mul_lt_mul_of_pos_left (by omega : r-1 < r)
      (pow_pos (Fintype.card_pos (α := C)) P.card)
    by_cases u : i ∈ T
    · rw [card_erase_of_mem u]; omega
    · rw [erase_eq_of_notMem u]; omega
  obtain ⟨z,_,u⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := T.erase i) (t := univ) (f := g) (n := r-1) (fun _ _ => mem_univ _) num
  refine ⟨_,filter_subset _ (T.erase i),Nat.le_of_pred_lt u,?_⟩
  intro c hc d hd a ha
  exact congrFun ((mem_filter.mp hc).2.trans (mem_filter.mp hd).2.symm) ⟨a,ha⟩

theorem extend (f : V → V → V → C)
    (big : base (Fintype.card C) s ^ s ≤ I.card) (l : r ≤ s) :
    ∃ P ⊆ I, P.card = r ∧ ∃ T ⊆ I,
      base (Fintype.card C) s ^ (s-r) ≤ T.card ∧
      (∀ a ∈ P, ∀ b ∈ T, a < b) ∧ EndStable f P T := by
  induction r with
  | zero => exact ⟨∅,empty_subset _,rfl,I,Subset.rfl,big,by simp,by simp [EndStable]⟩
  | succ r ih =>
    obtain ⟨P,hP,w,T,hT,e,d,z⟩ := ih (by omega)
    let m := base (Fintype.card C) s ^ (s-(r+1))
    have a : 0 < m := pow_pos (Nat.succ_pos _) _
    have t : (Fintype.card C)^s * m + 1 ≤ T.card := by
      rw [show s-r = s-(r+1)+1 by omega,pow_succ',base,add_mul,one_mul] at e
      exact (Nat.add_le_add_left a _).trans e
    have t' := card_pos.mp (show 0 < T.card by omega)
    let i := T.min' t'
    have hi : i ∈ T := min'_mem _ _
    have v : i ∉ P := fun b => (d _ b _ hi).false
    obtain ⟨U,u,g,y⟩ := reserve_next f (P := P) (by omega) t i
    have uu := u.trans (erase_subset i T)
    have b (j : V) (hj : j ∈ U) : i < j :=
      lt_of_le_of_ne (min'_le T j (uu hj)) (mem_erase.mp (u hj)).1.symm
    refine ⟨insert i P,insert_subset (hT hi) hP,by rw [card_insert_of_notMem v,w],
      U,uu.trans hT,g,?_,?_⟩
    · intro x hx j hj
      rcases mem_insert.mp hx with rfl|c
      · exact b _ hj
      · exact d _ c _ (uu hj)
    · have incl : insert i P ∪ U ⊆ P ∪ T :=
        union_subset (insert_subset (mem_union_right _ hi) subset_union_left)
          (uu.trans subset_union_right)
      have after (j : V) (hj : j ∈ insert i P ∪ U) (t : i < j) : j ∈ U := by
        rcases mem_union.mp hj with h|h
        · rcases mem_insert.mp h with g'|g'
          · exact (t.ne g'.symm).elim
          · exact (t.asymm (d j g' _ hi)).elim
        · exact h
      intro x hx j hj lt c hc e' he lc le
      have x' : x ∈ P := by
        rcases mem_insert.mp hx with a'|a'
        · rw [a'] at lt
          rcases mem_insert.mp hj with g'|g'
          · exact (lt.ne g'.symm).elim
          · exact (lt.asymm (d j g' _ hi)).elim
        · exact a'
      rcases mem_insert.mp hj with rfl|j'
      · exact y c (after c hc lc) e' (after e' he le) x x'
      · exact z x x' j j' lt c (incl hc) e' (incl he) lc le

end Triples

#print axioms Triples.reserve_next
#print axioms Triples.extend
end Bounds86
