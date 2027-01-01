import ErdosGraph3.TriangleChoicesOverlap

/-!
# The output always avoids triangles

Each triangle requests opposite values for its marked and
unmarked edges. Hence they cannot all survive.
-/

noncomputable section
namespace Bounds667.Choices
open Finset SimpleGraph Real
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds159.Weight (Book)

open Bounds667.Square (NoTri marked is_marked)
variable [Fintype V] {σ : Finset (Finset V)}

lemma consistent (i : (prune G σ).Adj x y) (j : #T = 3) (l : G.IsClique (T : Set V))
    (u : x ∈ T) (v : y ∈ T) : marked T {x,y} ↔ T ∈ σ := by
  have t : T ∈ support G {x,y} :=
    mem_support.mpr ⟨j,l,insert_subset u (singleton_subset_iff.mpr v)⟩
  have h := i.2
  have b : T ∈ σ ∩ support G {x,y} ↔ T ∈ desired G {x,y} := by rw [h]
  simpa only [mem_inter,desired,mem_filter,t,and_true,true_and] using b.symm

theorem triangle_free (G : SimpleGraph V) (σ : Finset (Finset V)) : NoTri (prune G σ) := by
  intro x y z i j l
  have a := i.1
  have b := j.1
  have c := l.1
  let T : Finset V := {x,y,z}
  have e : #T = 3 := by simp [T,a.ne,b.ne,c.ne]
  have r : G.IsClique (T : Set V) := by
    rw [show T = insert x ({y,z} : Finset V) by rfl,coe_insert]
    apply IsClique.insert (by simpa [b.ne] using b)
    intro u h _
    simp only [mem_coe,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact a
    exact c
  have u := consistent i e r (by simp [T]) (by simp [T])
  have v := consistent j e r (by simp [T]) (by simp [T])
  have w := consistent l e r (by simp [T]) (by simp [T])
  have t : T.Nonempty := ⟨x,by simp [T]⟩
  rw [is_marked t] at u v w
  have h := t.choose_spec
  change t.choose ∈ ({x,y,z} : Finset V) at h
  simp only [mem_insert,mem_singleton] at h
  rcases h with h|h|h <;>
    simp only [h,mem_insert,mem_singleton,a.ne,b.ne,c.ne,a.ne.symm,b.ne.symm,c.ne.symm] at u v w <;>
    tauto
#print axioms consistent
#print axioms triangle_free
end Bounds667.Choices
