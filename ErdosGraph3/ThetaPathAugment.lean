import ErdosGraph3.ThetaPathPack

/-!
# Replacing one path by two

Two unused second vertices cannot attach to opposite ends of a
selected internal edge. This uses optimality of the packing and
works even if the two neighbourhoods overlap.
-/

noncomputable section
namespace Bounds766.Theta
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y a b u v : V}
  {t n k l m : ℕ} {S T : Finset (V × V)} {p q : V × V}

variable [Fintype V]

def Top (G : SimpleGraph V) (x y : V) (S : Finset (V × V)) :=
  Pack G x y S ∧ ∀ T, Pack G x y T → #T ≤ #S

def used (S : Finset (V × V)) : Finset V := S.image Prod.fst ∪ S.image Prod.snd

theorem optimal (G : SimpleGraph V) (x y : V) : ∃ S, Top G x y S := by
  let C := (univ : Finset (V × V)).powerset.filter (Pack G x y)
  have e : (∅ : Finset (V × V)) ∈ C := by simp [C,Pack]
  obtain ⟨S,hS,top⟩ := exists_max_image C card ⟨∅,e⟩
  exact ⟨S,(mem_filter.mp hS).2,fun _ h => top _ (mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _),h⟩)⟩

omit [Fintype V] in
lemma outside (m : b ∉ used S) (h : p ∈ S) : b ≠ p.1 ∧ b ≠ p.2 := by
  exact ⟨fun e => m (mem_union_left _ (mem_image.mpr ⟨p,h,e.symm⟩)),
    fun e => m (mem_union_right _ (mem_image.mpr ⟨p,h,e.symm⟩))⟩

omit [Fintype V] in
theorem Top.block (h : Top G x y S) : Block G x y (used S) := by
  intro a b r
  by_contra! miss
  have w : ∀ q ∈ S, Separate (a,b) q := by
    intro q hq
    exact ⟨(outside miss.1 hq).1,(outside miss.1 hq).2,outside miss.2 hq⟩
  have d : (a,b) ∉ S := fun g => (w _ g).1 rfl
  have q := h.2 _ (h.1.add r w)
  rw [card_insert_of_notMem d] at q
  omega

omit [Fintype V] in
theorem Top.switch (h : Top G x y S) (hp : p ∈ S) (nb : b ∉ used S)
    (nv : v ∉ used S) (bv : b ≠ v)
    (r : Route G x y (p.1,b)) (s : Route G x y (p.2,v)) : False := by
  have e : Pack G x y (S.erase p) :=
    ⟨fun _ hq => h.1.1 _ (mem_of_mem_erase hq),
     fun _ hq _ hu => h.1.2 _ (mem_of_mem_erase hq) _ (mem_of_mem_erase hu)⟩
  have f : ∀ q ∈ S.erase p, Separate (p.1,b) q ∧ Separate (p.2,v) q := by
    intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have z := h.1.2 _ hp _ mem ne.symm
    exact ⟨⟨z.1,z.2.1,outside nb mem⟩,⟨z.2.2.1,z.2.2.2,outside nv mem⟩⟩
  have a := e.add s (fun _ hq => (f _ hq).2)
  have w : ∀ q ∈ insert (p.2,v) (S.erase p), Separate (p.1,b) q := by
    intro q hq
    rcases mem_insert.mp hq with rfl|t
    · exact ⟨(h.1.1 _ hp).2.1.ne,(outside nv hp).1.symm,(outside nb hp).2,bv⟩
    exact (f _ t).1
  have d : (p.2,v) ∉ S.erase p := fun g => (f _ g).2.1 rfl
  have c : (p.1,b) ∉ insert (p.2,v) (S.erase p) := fun g => (w _ g).1 rfl
  have q := h.2 _ (a.add r w)
  rw [card_insert_of_notMem c,card_insert_of_notMem d,card_erase_of_mem hp] at q
  omega

#print axioms optimal
#print axioms Top.block
#print axioms Top.switch
end Bounds766.Theta
