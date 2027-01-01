import ErdosGraph3.ThreeEdgesHandle

/-!
# Finding the two roots of the remaining path

Suppose no vertex has two neighbours in the core. A
two-vertex remainder of minimum degree two has its own
edge and exactly one link to the core at each end.
-/

noncomputable section
namespace Bounds545.Three
open Finset SimpleGraph Bounds87 Bounds545.Forest Bounds545.Sparse RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J K X Y : Finset W} {x y z u r₁ r₂ : V} {v w v₁ v₂ p₁ p₂ : W}
  {i k m n f a b d h r t N : ℕ} {e : V → W}


lemma nontrivial (i : Disjoint A D) (u : D.Nonempty)
    (p : ∀ x ∈ D, Bounds567.deg G A x ≤ 1)
    (h : ∀ x ∈ D, 2 ≤ Bounds567.deg G (A ∪ D) x) : 2 ≤ #D := by
  obtain ⟨x,a⟩ := u
  by_contra! t
  have e : D = {x} := eq_singleton_iff_unique_mem.mpr
    ⟨a,fun y l => card_le_one_iff.mp (by omega : #D ≤ 1) l a⟩
  have v := h x a
  rw [e,union_singleton,increase G (show x ∉ A from fun k => disjoint_left.mp i k a),
    if_neg (G.irrefl (v := x))] at v
  have := p x a
  omega

lemma root (i : x ∉ A) (j : y ∉ A) (e : x ≠ y)
    (p : Bounds567.deg G A x ≤ 1) (h : 2 ≤ Bounds567.deg G (A ∪ {x,y}) x) :
    G.Adj x y ∧ ∃ z ∈ A, G.Adj x z ∧ ∀ w ∈ A, G.Adj x w → w = z := by
  rw [union_insert,union_singleton,increase G (by simp [i,e] : x ∉ insert y A),
    if_neg (G.irrefl (v := x)),add_zero,increase G j] at h
  split at h
  next a =>
    obtain ⟨z,b⟩ := card_pos.mp (show 0 < #(Bounds567.near G A x) by
      change 0 < Bounds567.deg G A x; omega)
    obtain ⟨l,t⟩ := Bounds567.mem_near.mp b
    exact ⟨a.symm,z,l,t,fun w m r => Bridge.end_size.mpr p w m z l r t⟩
  omega

#print axioms nontrivial
#print axioms root
end Bounds545.Three
