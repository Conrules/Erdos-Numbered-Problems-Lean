import ErdosGraph3.RootedPlaces

/-!
# Joining disjoint partial embeddings

The links across the two vertex sets are checked only
on actual pattern edges. In applications either the
two parts have no crossing edges or all available
crossings in the host have the desired colour.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {k m n f a b d h r t N : ℕ} {e : V → W}

lemma Places.join {f : V → W} (l : Places G D C S e) (r : Places G P C T f)
    (i : Disjoint D P) (j : Disjoint S T) (a : S ⊆ U) (b : T ⊆ U)
    (q : ∀ x ∈ D, ∀ y ∈ P, G.Adj x y → C.Adj (e x) (f y)) :
    Lands G (D ∪ P) C U := by
  let g (x : V) := if x ∈ D then e x else f x
  have v (x : V) (h : x ∈ D) : g x = e x := if_pos h
  have w (x : V) (h : x ∈ P) : g x = f x :=
    if_neg (fun k => disjoint_left.mp i k h)
  refine ⟨g,?_,?_,?_⟩
  · intro x m
    rcases mem_union.mp m with k|k
    · rw [v _ k];exact a (l.maps _ k)
    rw [w _ k];exact b (r.maps _ k)
  · intro x s y t u
    rcases mem_union.mp s with h|h <;> rcases mem_union.mp t with k|k
    · rw [v _ h,v _ k] at u;exact l.inj h k u
    · rw [v _ h,w _ k] at u
      exact (disjoint_left.mp j (l.maps _ h) (u.symm ▸ r.maps _ k)).elim
    · rw [w _ h,v _ k] at u
      exact (disjoint_left.mp j (l.maps _ k) (u ▸ r.maps _ h)).elim
    rw [w _ h,w _ k] at u;exact r.inj h k u
  intro x s y t u
  rcases mem_union.mp s with h|h <;> rcases mem_union.mp t with k|k
  · rw [v _ h,v _ k];exact l.edges _ h _ k u
  · rw [v _ h,w _ k];exact q _ h _ k u
  · rw [w _ h,v _ k];exact (q _ k _ h u.symm).symm
  rw [w _ h,w _ k];exact r.edges _ h _ k u

lemma Lands.insert (h : Places G D C S e) (a : x ∉ D) (b : v ∉ S)
    (i : S ⊆ T) (j : v ∈ T) (q : ∀ y ∈ D, G.Adj x y → C.Adj v (e y)) :
    Lands G (insert x D) C T := by
  have l : Places G {x} C {v} (fun _ => v) := by
    refine ⟨by simp,?_,?_⟩
    · simp [Set.InjOn]
    simp
  rw [←singleton_union]
  apply l.join h (disjoint_singleton_left.mpr a) (disjoint_singleton_left.mpr b)
    (singleton_subset_iff.mpr j) i
  intro z w
  obtain rfl := mem_singleton.mp w
  exact q

#print axioms Places.join
#print axioms Lands.insert
end Bounds545.Forest
