import ErdosGraph3.RootedJoin

/-!
# Embedding the forest one vertex at a time

Use closed neighbourhoods. The old image of the unique
earlier neighbour is already occupied, so the fresh
choice cannot coincide with it.
-/

noncomputable section
namespace Bounds545.Forest
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {C : SimpleGraph W}
  {A B D P Q R' : Finset V} {S T U J : Finset W} {x y : V} {v w : W}
  {k m n f a b d h r t N : ℕ} {e : V → W}

def Plenty (C : SimpleGraph W) (S : Finset W) (k : ℕ) :=
  k ≤ #S ∧ ∀ v ∈ S, k ≤ #(ball C S v)

lemma fresh (h : #D < #T) (e : V → W) : ∃ w ∈ T, w ∉ D.image e := by
  by_contra! i
  exact h.not_ge ((card_le_card (show T ⊆ D.image e from fun w j => i w j)).trans
    card_image_le)

lemma Plenty.add (p : Plenty C S k) (g : Lands G D C S) (q : #D < k)
    (i : x ∉ D) (l : End G D x) : Lands G (insert x D) C S := by
  obtain ⟨e,h⟩ := g
  let U := D.image e
  have z : Places G D C U e := ⟨fun _ a => mem_image_of_mem _ a,h.inj,h.edges⟩
  have t : U ⊆ S := by
    intro w a
    obtain ⟨y,b,rfl⟩ := mem_image.mp a
    exact h.maps y b
  by_cases b : ∃ y ∈ D, G.Adj x y
  · obtain ⟨y,u,a⟩ := b
    obtain ⟨w,m,r⟩ := fresh (q.trans_le (p.2 _ (h.maps y u))) e
    obtain ⟨j,d⟩ := mem_ball.mp m
    refine Lands.insert z i r t j ?_
    intro v f c
    rw [l v f y u c a]
    refine Classical.byContradiction fun n => d ⟨?_,fun h' => n h'.symm⟩
    intro eq
    exact r (eq ▸ mem_image_of_mem e u)
  obtain ⟨w,m,r⟩ := fresh (q.trans_le p.1) e
  exact Lands.insert z i r t m (fun y u a => (b ⟨y,u,a⟩).elim)

theorem Grows.place (g : Grows G A B) (a : Disjoint A B) (p : Plenty C S k)
    (q : #A+#B ≤ k) (u : Lands G A C S) : Lands G (A ∪ B) C S := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl|l
    · simpa using u
    obtain ⟨x,i,v⟩ := g B Subset.rfl l
    have s : B.erase x ⊆ B := erase_subset _ _
    have j := card_erase_add_one i
    have z := ih _ (erase_ssubset i) (g.mono Subset.rfl s) (a.mono_right s) (by omega)
    have b : x ∉ A ∪ B.erase x := by
      simp [show x ∉ A from fun b => disjoint_left.mp a b i]
    have w : #(A ∪ B.erase x) < k := (card_union_le _ _).trans_lt (by omega)
    simpa only [←union_insert,insert_erase i] using
      p.add z w b (v.mono (union_subset_union Subset.rfl s))

#print axioms fresh
#print axioms Plenty.add
#print axioms Grows.place
end Bounds545.Forest
