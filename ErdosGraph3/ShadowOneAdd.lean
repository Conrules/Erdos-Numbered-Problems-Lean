import ErdosGraph3.ShadowOneWindow

/-!
# An overlap step uses only two old vertices

A new edge meeting two old vertices must be unmarked.
Applying the same argument after adjoining it excludes
any third old vertex.
-/

noncomputable section
namespace Bounds1178.Single
open Finset Filter Bounds1178.Blocks Bounds1178.Many Bounds1178.Trim Bounds1178.Angles
open scoped Classical

variable {V : Type} {H B S E F D : Finset (Finset V)} {h k κ n r : ℕ}
  {e f g j : Finset V} {i x y z u v : V} {ε δ : ℝ}
  {T R : Finset V → Finset V}

lemma Window.add (t : Window H B S h k x) (a : Sparse H h k) (b : Barrier H h k x B)
    (p : g ∈ H) (n : g ∉ S) (w : 2 ≤ #(points S ∩ g)) :
    Window H B (insert g S) h k x ∧ #(points S ∩ g) = 2 := by
  have m : g ∉ B := by
    intro j
    have r : g ⊆ points B := fun _ z => in_union j z
    have y := card_le_card (inter_subset_inter (Subset.refl (points S)) r)
    rw [inter_comm (points S) (points B)] at y
    have v := t.trace
    omega
  have u : Disjoint B (insert g S) := by
    rw [disjoint_insert_right]
    exact ⟨m,t.free⟩
  have s := card_union_add_card_inter (points S) g
  rw [← extend,t.size,a.shape.size p] at s
  have d := card_insert_of_notMem n
  have i := t.few
  have y := window a b (insert_subset p t.sub)
    (more (subset_insert _ _) t.hit) u (by omega) (by rw [d,Nat.add_mul,one_mul]; omega)
  have j := y.size
  rw [d,Nat.add_mul,one_mul] at j
  exact ⟨y,by omega⟩

lemma glue (s : Shrink S r 1 T) (q : Shrink F r 1 R) (p : Disjoint S F)
    (u : ∀ e ∈ S, ∀ f ∈ F, #(T e ∩ R f) ≤ 1) :
    ∃ J, Shrink (S ∪ F) r 1 J := by
  let J (e : Finset V) := if e ∈ S then T e else R e
  have j (e : Finset V) (i : e ∈ S) : J e = T e := if_pos i
  have l (f : Finset V) (m : f ∈ F) : J f = R f :=
    if_neg (fun w => disjoint_left.mp p w m)
  refine ⟨J,?_,?_,?_⟩
  · intro e m
    rcases mem_union.mp m with z|z
    · rw [j e z]; exact s.sub z
    · rw [l e z]; exact q.sub z
  · intro e m
    rcases mem_union.mp m with z|z
    · rw [j e z]; exact s.size z
    · rw [l e z]; exact q.size z
  · intro e f m i d
    rcases mem_union.mp m with z|z <;> rcases mem_union.mp i with w|w
    · rw [j e z,j f w]; exact s.small z w d
    · rw [j e z,l f w]; exact u e z f w
    · rw [l e z,j f w,inter_comm]; exact u f w e z
    · rw [l e z,l f w]; exact q.small z w d

#print axioms Window.add
#print axioms glue
end Bounds1178.Single
