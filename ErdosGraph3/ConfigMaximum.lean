import ErdosGraph3.ConfigBase

/-!
# The finite maximum and its boundary cases

Fewer than s edges always suffice for avoidance whenever
they are available. If the host is smaller than v, the
convention using an exact v-set admits all r-sets.
-/

noncomputable section
namespace Bounds1157
open Finset Filter
open scoped Classical

variable {V : Type} {H S F E G : Finset (Finset V)} {e f : Finset V}
  {a b d h k m n r s t u v : ℕ} {ε c : ℝ}

lemma all_uniform (n r : ℕ) : Uniform (allEdges n r) r :=
  fun _ m => (mem_powersetCard.mp m).2

lemma all_card (n r : ℕ) : #(allEdges n r) = n.choose r := by simp [allEdges]

lemma le_ex_of_not {H : Finset (Finset (Fin n))} (u : Uniform H r)
    (a : ¬Contains H v s) : #H ≤ ex n r v s := by
  apply Finset.le_sup (f := card)
  refine mem_filter.mpr ⟨mem_powerset.mpr ?_,a⟩
  intro e i
  exact mem_powersetCard.mpr ⟨subset_univ _,u i⟩

lemma le_ex {H : Finset (Finset (Fin n))} (u : Uniform H r) (a : Avoid H v s) :
    #H ≤ ex n r v s := le_ex_of_not u a.not_contains

lemma ex_le (p : v ≤ n)
    (q : ∀ H : Finset (Finset (Fin n)), Uniform H r → Avoid H v s → #H ≤ m) :
    ex n r v s ≤ m := by
  apply Finset.sup_le
  intro H i
  obtain ⟨b,t⟩ := mem_filter.mp i
  exact q H ((all_uniform n r).sub (mem_powerset.mp b)) (avoid_of_not (by simpa using p) t)

theorem attained (n r v : ℕ) (q : 0 < s) (p : v ≤ n) :
    ∃ H : Finset (Finset (Fin n)), Uniform H r ∧ Avoid H v s ∧ #H = ex n r v s := by
  let Z := (allEdges n r).powerset.filter (fun H => ¬Contains H v s)
  have z : (∅ : Finset (Finset (Fin n))) ∈ Z := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩
    rintro ⟨D,_,m⟩
    simp only [filter_empty,card_empty] at m
    omega
  obtain ⟨H,i,e⟩ := exists_mem_eq_sup Z ⟨_,z⟩ card
  obtain ⟨b,t⟩ := mem_filter.mp i
  exact ⟨H,(all_uniform n r).sub (mem_powerset.mp b),
    avoid_of_not (by simpa using p) t,e.symm⟩

lemma ceiling (n r v s : ℕ) : ex n r v s ≤ n.choose r := by
  refine Finset.sup_le ?_
  intro H i
  exact (card_le_card (mem_powerset.mp (mem_filter.mp i).1)).trans (all_card n r).le

theorem short_host (p : n < v) (r s : ℕ) : ex n r v s = n.choose r := by
  refine le_antisymm (ceiling ..) ((all_card n r).ge.trans (le_ex_of_not (all_uniform n r) ?_))
  rintro ⟨D,t,_⟩
  have y := card_le_univ D
  rw [Fintype.card_fin,t] at y
  omega

lemma few (n r v : ℕ) (q : 0 < s) :
    min (n.choose r) (s-1) ≤ ex n r v s := by
  obtain ⟨H,b,t⟩ := exists_subset_card_eq (show min (n.choose r) (s-1) ≤ #(allEdges n r) by
    rw [all_card]; exact min_le_left _ _)
  refine t.ge.trans (le_ex ((all_uniform n r).sub b) ?_)
  intro F p z
  have := card_le_card p
  omega

#print axioms le_ex
#print axioms ex_le
#print axioms attained
#print axioms ceiling
#print axioms short_host
#print axioms few
end Bounds1157
