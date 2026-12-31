import ErdosGraph3.ErdosRadoBudget

/-!
# The Erdős–Rado recursion for two colours

Select a monochromatic r-uniform set on the stabilised vertices,
then append one vertex of the nonempty tail. Removing the largest
vertex from each test edge reduces its colour to the r-uniform case.
-/

noncomputable section
namespace Bounds562.Rado
open Finset Bounds86
open scoped Classical

variable {V : Type} [LinearOrder V] {S T U P E : Finset V}
  {x y z : V} {i j k m n r : ℕ} {c : Finset V → Bool}

lemma Stable.append (w : Stable r c S T) {Q : Finset V} (u : Q ⊆ S)
    {b : Bool} (a : MonoOn r (fun D => c (insert z D)) Q b) (j : z ∈ T) :
    MonoOn (r+1) c (insert z Q) b := by
  intro E h e
  let y := E.max' (card_pos.mp (by omega))
  have i : y ∈ E := max'_mem _ _
  have g : ∀ x ∈ E.erase y, x < y := fun x f =>
    lt_of_le_of_ne (le_max' E _ (mem_erase.mp f).2) (mem_erase.mp f).1
  have v : E.erase y ⊆ Q := by
    intro x d
    rcases mem_insert.mp (h (mem_erase.mp d).2) with l|l
    · subst x
      have p := g z d
      rcases mem_insert.mp (h i) with t|t
      · exact (p.ne t.symm).elim
      exact (lt_asymm p (w.order y (u t) z j)).elim
    exact l
  have ymem : y ∈ S ∪ T := (insert_subset (mem_union_right _ j)
    (u.trans subset_union_left)) (h i)
  have m : #(E.erase y) = r := by rw [card_erase_of_mem i,e,Nat.add_sub_cancel]
  have t := w.same _ (v.trans u) m y ymem g z j
  rw [insert_erase i] at t
  exact t.trans (a _ v m)

theorem lift (p : 0 < r) (h : bill r (R r k) < #P) (c : Finset V → Bool) :
    ∃ Q ⊆ P, #Q = k+1 ∧ ∃ z, MonoOn (r+1) c Q z := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨S,i,T,j,e,w,g⟩ := reserve l _ P c h
  obtain ⟨z,m⟩ := card_pos.mp (left_over h g)
  obtain ⟨Q,u,v,b,a⟩ := extract S e.ge (fun E => c (insert z E))
  have n : z ∉ Q := fun t => w.fresh m (u t)
  exact ⟨insert z Q,insert_subset (j m) (u.trans i),by rw [card_insert_of_notMem n,v],
    b,w.append u a m⟩

theorem recursion (p : 0 < r) (k : ℕ) : R (r+1) (k+1) ≤
    (∑ i ∈ range (R r k), 2^(i.choose r))+1 := by
  apply upper.mpr
  intro c
  obtain ⟨Q,_,i,g⟩ := lift p (P := univ) (c := c)
    (by rw [card_univ,Fintype.card_fin]; exact Nat.lt_succ_self _)
  exact ⟨Q,i,g⟩

#print axioms Stable.append
#print axioms lift
#print axioms recursion
end Bounds562.Rado
