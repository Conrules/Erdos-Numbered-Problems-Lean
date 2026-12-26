import ErdosGraph3.RadoSparse
import ErdosGraph3.RadoDigraph

/-!
# Splitting the neighbourhoods for every transitive tournament

An independent-set bound is inherited on both sides. The bound on
the forbidden tournament drops by one, because the centre may be
prepended on one side or appended on the other.
-/

noncomputable section
namespace Bounds112
open Finset HardCore
open scoped Classical

structure Avoid {V : Type} (G : V → V → Prop) (k m : ℕ) (S : Finset V) : Prop where
  cap : ∀ I ⊆ S, Independent G I → #I ≤ k
  free : ∀ l : List V, (∀ x ∈ l, x ∈ S) → l.length = m → l.Nodup → ¬ l.Pairwise G

namespace Avoid
variable {V : Type} {G : V → V → Prop} {S R : Finset V} {x : V} {k m : ℕ}

theorem base (h : Avoid G k 2 S) : Independent G S := by
  intro x hx y hy n a
  exact h.free [x,y] (by simp [hx,hy]) rfl (by simp [n]) (by simp [a])

theorem base_degree (h : Avoid G k 2 S) {D : ℝ} (hd : 0 ≤ D) : Sparse G S D := by
  intro x hx
  have e : rim G x S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨ys,n,a|a⟩ := in_rim.mp hy
    · exact h.base _ hx _ ys n a
    · exact h.base _ ys _ hx n.symm a
  rwa [degree,e,card_empty,Nat.cast_zero]

theorem front (h : Avoid G k (m+1) S) (hx : x ∈ S)
    (sub : R ⊆ rim G x S) (f : ∀ y ∈ R, G x y) : Avoid G k m R := by
  have inc := sub.trans (rim_sub ..)
  refine ⟨fun I i => h.cap I (i.trans inc),?_⟩
  intro l mem len nd pw
  have a : x ∉ l := fun j => (in_rim.mp (sub (mem x j))).2.1 rfl
  refine h.free (x::l) ?_ (by simp [len]) (List.nodup_cons.mpr ⟨a,nd⟩)
    (List.pairwise_cons.mpr ⟨fun _ j => f _ (mem _ j),pw⟩)
  intro y hy
  rcases List.mem_cons.mp hy with rfl|b
  · exact hx
  · exact inc (mem _ b)

theorem back (h : Avoid G k (m+1) S) (hx : x ∈ S)
    (sub : R ⊆ rim G x S) (f : ∀ y ∈ R, G y x) : Avoid G k m R := by
  have inc := sub.trans (rim_sub ..)
  refine ⟨fun I i => h.cap I (i.trans inc),?_⟩
  intro l mem len nd pw
  have a : x ∉ l := fun j => (in_rim.mp (sub (mem x j))).2.1 rfl
  refine h.free (l ++ [x]) ?_ (by simp [len]) (List.nodup_append_comm.mpr
    (List.nodup_cons.mpr ⟨a,nd⟩)) ?_
  · intro y hy
    rcases List.mem_append.mp hy with b|b
    · exact inc (mem _ b)
    · rwa [List.mem_singleton.mp b]
  · refine List.pairwise_append.mpr ⟨pw,by simp,?_⟩
    intro y hy z hz
    rw [List.mem_singleton.mp hz]
    exact f _ (mem y hy)

theorem split (h : Avoid G k (m+1) S) (hx : x ∈ S) (r : R ⊆ rim G x S) :
    ∃ A B : Finset V, A ∪ B = R ∧ Disjoint A B ∧ Avoid G k m A ∧ Avoid G k m B := by
  let A := R.filter (fun y => G x y)
  let B := R \ A
  refine ⟨A,B,union_sdiff_of_subset (filter_subset ..),
    disjoint_left.mpr (fun _ i j => (mem_sdiff.mp j).2 i),
    h.front hx ((filter_subset ..).trans r) (fun _ i => (mem_filter.mp i).2),
    h.back hx (sdiff_subset.trans r) ?_⟩
  intro y hy
  obtain ⟨ys,yn⟩ := mem_sdiff.mp hy
  exact (in_rim.mp (r ys)).2.2.resolve_left (fun e => yn (mem_filter.mpr ⟨ys,e⟩))

theorem degree_bound (h : Avoid G k (m+1) S) {P : ℝ}
    (bound : ∀ R, Avoid G k m R → (#R : ℝ) ≤ P) : Sparse G S (2*P) := by
  intro x hx
  obtain ⟨A,B,e,d,a,b⟩ := h.split hx (Subset.refl _)
  rw [degree,← e,card_union_of_disjoint d,Nat.cast_add]
  linarith only [bound A a,bound B b]

end Avoid

#print axioms Avoid.split
#print axioms Avoid.degree_bound
end Bounds112
