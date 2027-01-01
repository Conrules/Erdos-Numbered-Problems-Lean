import ErdosGraph3.DegenerateChoice

/-!
# Preserving every candidate budget

Only adjacent, still unplaced vertices incur a charge.
The threshold before the step is r times the one after
the step for such a vertex.
-/

noncomputable section
namespace Bounds545.Sparse
open Finset SimpleGraph Bounds567 Bounds545.Forest RamseyGaps
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {i k m n f s z a b d h r t N : ℕ} {e : V → W}

lemma add_one (h : Places G D C S e) (w : v ∈ pool G D C S e x) (i : x ∉ D)
    (j : v ∉ D.image e) :
    ∃ f, Places G (insert x D) C S f ∧ f x = v ∧ ∀ z ∈ D, f z = e z := by
  let f (y : V) := if y = x then v else e y
  have b : f x = v := if_pos rfl
  have a (y : V) (l : y ∈ D) : f y = e y := if_neg (fun q : y = x => i (q ▸ l))
  obtain ⟨s,p⟩ := member.mp w
  refine ⟨f,⟨?_,?_,?_⟩,b,a⟩
  · intro y u
    rcases mem_insert.mp u with rfl|l
    · rwa [b]
    rw [a _ l];exact h.maps _ l
  · intro y u z t g
    rcases mem_insert.mp u with rfl|l <;> rcases mem_insert.mp t with rfl|m
    · rfl
    · rw [b,a _ m] at g;exact (j (g.symm ▸ mem_image_of_mem e m)).elim
    · rw [a _ l,b] at g;exact (j (g ▸ mem_image_of_mem e l)).elim
    rw [a _ l,a _ m] at g;exact h.inj l m g
  intro y u z t g
  rcases mem_insert.mp u with rfl|l <;> rcases mem_insert.mp t with rfl|m
  · exact (g.ne rfl).elim
  · rw [b,a _ m];exact p _ m g
  · rw [a _ l,b];exact (p _ l g.symm).symm
  rw [a _ l,a _ m];exact h.edges _ l _ m g

theorem Good.next (g : Good G A D C S r z d e) (h : Stable C S r z)
    (p : 0 < z) (q : 0 < r) (u : D ⊆ A) (t : x ∈ A) (i : x ∉ D)
    (b : deg G D x ≤ d) : ∃ f, Good G A (insert x D) C S r z d f := by
  have l := (quota_le q _ _ _ _).trans (g.many x t i b)
  obtain ⟨v,w,j,f⟩ := choose h p (pool G D C S e) (fun _ _ => pool_sub) u e l t
  obtain ⟨a,c,m,k⟩ := add_one g.toPlaces w i j
  refine ⟨a,c,?_⟩
  intro y y₀ y₁ y₂
  have n := g.many y y₀ (fun t => y₁ (mem_insert_of_mem t))
    ((deg_mono G (subset_insert _ _) _).trans y₂)
  by_cases e : G.Adj y x
  · rw [pool_add e k,m,deg_add i e]
    rw [deg_add i e] at y₂
    rw [quota_step (show deg G D y < d from y₂)] at n
    apply le_of_mul_le_mul_left _ q
    refine n.trans (f y y₀ ?_)
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos #A)).trans
      ((quota_le q _ _ _ _).trans (g.many y y₀ (fun t => y₁ (mem_insert_of_mem t)) (by omega)))
  rw [deg_same D e,pool_same e k]
  exact n

#print axioms add_one
#print axioms Good.next
end Bounds545.Sparse
