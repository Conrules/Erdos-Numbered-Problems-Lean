import ErdosGraph3.ErdosRadoStable

/-!
# The finite Erdős–Rado sum

The exact resource invariant counts a surviving tail vertex at
weight 2^choose(i,r) after i choices. Spending one such vertex
and refining the tail loses at most this weight.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

variable {V : Type} [LinearOrder V] {S T U P E : Finset V}
  {x y z : V} {i j k m n r : ℕ} {c : Finset V → Bool}

def bill (r m : ℕ) : ℕ := ∑ i ∈ range m, 2^(i.choose r)

lemma bill_step (r m : ℕ) : bill r (m+1) = bill r m + 2^(m.choose r) :=
  sum_range_succ _ _

lemma pay (h : n ≤ bill (r+1) i + 2^(i.choose (r+1)) * k)
    (e : 0 < k) (j : k-1 ≤ 2^(i.choose r) * m) :
    n ≤ bill (r+1) (i+1) + 2^((i+1).choose (r+1)) * m := by
  rw [bill_step,Nat.choose_succ_succ,add_comm (i.choose r),pow_add,
    add_assoc,mul_assoc]
  refine h.trans (Nat.add_le_add_left ?_ _)
  simpa only [mul_add,mul_one] using
    Nat.mul_le_mul_left (2^(i.choose (r+1))) (show k ≤ 1+2^(i.choose r)*m by omega)

lemma left_over (p : bill r i < n) (h : n ≤ bill r i + 2^(i.choose r)*m) :
    0 < m := by
  by_contra! e
  simp [Nat.eq_zero_of_le_zero e] at h
  exact p.not_ge h

theorem reserve (r i : ℕ) (P : Finset V) (c : Finset V → Bool) (p : bill (r+1) i < #P) :
    ∃ S ⊆ P, ∃ T ⊆ P, #S = i ∧ Stable (r+1) c S T ∧
      #P ≤ bill (r+1) i + 2^(i.choose (r+1))*#T := by
  induction i with
  | zero =>
    refine ⟨∅,empty_subset _,P,Subset.rfl,rfl,⟨by simp,?_⟩,by simp [bill]⟩
    intro E h e
    simp [subset_empty.mp h] at e
  | succ i ih =>
    have a := p
    rw [bill_step] at a
    have ap := lt_of_le_of_lt (Nat.le_add_right _ _) a
    obtain ⟨S,u,T,v,e,w,h⟩ := ih ap
    have b := left_over ap h
    let x := T.min' (card_pos.mp b)
    have j : x ∈ T := min'_mem _ _
    obtain ⟨U,g,d,t⟩ := refine_tail S (T.erase x) x r c
    have l : ∀ y ∈ U, x < y := fun y z =>
      lt_of_le_of_ne (min'_le T _ (mem_erase.mp (g z)).2) (mem_erase.mp (g z)).1.symm
    have f := g.trans (erase_subset x T)
    rw [e,card_erase_of_mem j] at d
    exact ⟨insert x S,insert_subset (v j) u,U,f.trans v,by rw [card_insert_of_notMem
      (w.fresh j),e],w.advance j l f t,pay h b d⟩

#print axioms pay
#print axioms reserve
end Bounds562.Rado
