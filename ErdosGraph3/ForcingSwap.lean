import ErdosGraph3.ForcingCut

/-!
# One edge missing from a complete cut

All single-edge deletions from a complete cut are isomorphic.
For a containment proof it suffices to move the missing edge
by two swaps. The parts can be unequal.
-/

noncomputable section
namespace Bounds766
open Finset SimpleGraph
open scoped Classical

variable {n k l m a b : ℕ} {G G' : SimpleGraph (Fin n)}
  {H K : SimpleGraph (Fin k)}

variable {s t d : ℕ} {A : Finset (Fin k)} {B : Finset (Fin n)}

variable {x y u v : Fin k}

lemma missing (h : K < across A) :
    ∃ x ∈ A, ∃ y ∉ A, ¬ K.Adj x y := by
  by_contra! bad
  apply h.not_ge
  intro x y r
  rcases r with r|r
  · exact bad _ r.1 _ r.2
  exact (bad _ r.2 _ r.1).symm

lemma only_one (s : K ≤ H) (w : H.edgeSet.ncard ≤ K.edgeSet.ncard + 1)
    (xy : H.Adj x y) (a : ¬K.Adj x y) (uv : H.Adj u v) (b : ¬K.Adj u v) :
    s(x,y) = s(u,v) := by
  let R := H.edgeFinset \ K.edgeFinset
  have c : #R ≤ 1 := by
    rw [edges,edges] at w
    dsimp [R]
    rw [card_sdiff_of_subset (edgeFinset_mono s)]
    omega
  exact card_le_one.mp c _ (by simp [R,xy,a]) _ (by simp [R,uv,b])

lemma swap_part (r : x ∈ A ↔ y ∈ A) (z : Fin k) :
    Equiv.swap x y z ∈ A ↔ z ∈ A := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> grind

theorem move_hole (xA : x ∈ A) (yA : y ∉ A) (uA : u ∈ A) (vA : v ∉ A) :
    ∃ p : Equiv.Perm (Fin k), p x = u ∧ p y = v ∧ ∀ z, p z ∈ A ↔ z ∈ A := by
  refine ⟨(Equiv.swap x u).trans (Equiv.swap y v),?_,?_,fun z => ?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem uA yA) (ne_of_mem_of_not_mem uA vA)]
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne
        (ne_of_mem_of_not_mem xA yA).symm (ne_of_mem_of_not_mem uA yA).symm,
        Equiv.swap_apply_left]
  rw [Equiv.trans_apply,swap_part (show y ∈ A ↔ v ∈ A by simp [yA,vA]),
    swap_part (show x ∈ A ↔ u ∈ A by simp [xA,uA])]

theorem across_survives (h : K < across A) : Survives K (across A) 1 := by
  obtain ⟨x,hx,y,hy,q⟩ := missing h
  intro J t d
  rcases t.eq_or_lt with rfl|lt
  · exact IsContained.of_le h.le
  obtain ⟨u,hu,v,hv,r⟩ := missing lt
  obtain ⟨p,px,py,mem⟩ := move_hole hx hy hu hv
  refine ⟨⟨⟨p,?_⟩,p.injective⟩⟩
  intro i j e
  have g : (across A).Adj (p i) (p j) := by
    simpa only [across,mem] using h.le e
  by_contra bad
  have same := only_one t d g bad (show (across A).Adj u v from .inl ⟨hu,hv⟩) r
  rw [← px,← py,Sym2.eq_iff] at same
  rcases same with ⟨a,b⟩|⟨a,b⟩
  · rw [p.injective a,p.injective b] at e
    exact q e
  rw [p.injective a,p.injective b] at e
  exact q e.symm

#print axioms move_hole
#print axioms across_survives
end Bounds766
