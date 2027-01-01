import ErdosGraph3.RigidSystemsPlace

/-!
# Exact criterion for the extra vertex

For a clique and a triangle meeting in just one vertex,
the Ramsey number exceeds R(n,n) precisely when the
outside graph admits n transversals of multiplicity at
most n−2. The forward direction assumes Wide n.
-/

noncomputable section
namespace Bounds545.Rigid
open Finset SimpleGraph RamseyGaps RamseyGaps.Trace Bounds545.Forest Bounds545.Ear
open scoped Classical

variable {V W : Type} {C : SimpleGraph W} {G : SimpleGraph V}
  {n d k t : ℕ} {A B : Finset V} {S T X Y Z D P Q : Finset W}
  {v w : W} {x y r : V} {F : Fin n → Finset W}

variable {J : Finset (W ⊕ Fin n)}

open Bounds87 Three
variable [Fintype V]

lemma Family.forced_red (h : Family C T n d F) (p : 3 ≤ n)
    (c : G.IsNClique n A) (l : diagonalGraphRamsey G ≤ RamseyGaps.diag n) :
    Lands G univ (assemble C F) (T.disjSum univ) := by
  have a : #(T.disjSum (univ : Finset (Fin n))) = RamseyGaps.diag n := by
    rw [card_disjSum,card_univ,Fintype.card_fin,h.size]
  rcases land (assemble C F) (T.disjSum univ) (l.trans a.ge) with x|⟨e,x⟩
  · exact x
  obtain ⟨i,j,r⟩ := clique_image x c
  have := h.blue p i j
  omega

theorem Family.triangle_lower (h : Family C T n d F) (p : 3 ≤ n) (q : d ≤ n-2)
    (c : G.IsNClique n A) (b : Triangle G A) :
    RamseyGaps.diag n < diagonalGraphRamsey G := by
  by_contra! l
  obtain ⟨e,u⟩ := h.forced_red p c l
  obtain ⟨r,s⟩ := h.location p q c u
  obtain ⟨x,y,z,j⟩ := b
  obtain ⟨i,t⟩ := r _ j.first
  obtain ⟨v,_,a⟩ := s x (mem_compl.mp (by rw [j.outside];simp))
  obtain ⟨w,_,d⟩ := s y (mem_compl.mp (by rw [j.outside];simp))
  have f := u.edges _ (mem_univ _) _ (mem_univ _) j.left
  have g := u.edges _ (mem_univ _) _ (mem_univ _) j.right
  have b' := u.edges _ (mem_univ _) _ (mem_univ _) j.link
  rw [a,t] at f
  rw [d,t] at g
  rw [a,d] at b'
  exact ((h.sets i).clique (show v ∈ F i from f) (show w ∈ F i from g)
    (show v ≠ w from (show C.Adj v w from b').ne)).2 b'

theorem triangle_iff (p : Wide n) (c : G.IsNClique n A) (b : Triangle G A) :
    RamseyGaps.diag n < diagonalGraphRamsey G ↔ ExistsFamily n (n-2) := by
  have q := p.1
  constructor
  · intro l
    obtain ⟨x,y,z,j⟩ := b
    obtain ⟨D,_,t⟩ := exceptional (j.model (by rw [c.card_eq];omega) (by simp))
      c.card_eq (union_compl A) p l
    exact t.exists_family
  rintro ⟨W,C,T,F,h⟩
  exact h.triangle_lower (by omega) le_rfl c b

theorem extra_iff (p : Wide n) (c : G.IsNClique n A) (b : Triangle G A) :
    diagonalGraphRamsey G = RamseyGaps.diag n + 1 ↔ ExistsFamily n (n-2) := by
  rw [← triangle_iff p c b]
  have q := p.1
  obtain ⟨x,y,z,j⟩ := b
  rcases Ear.triangle (j.model (by rw [c.card_eq];omega) (by simp))
      c q (union_compl A) with t|⟨t,_⟩ <;> omega

#print axioms Family.forced_red
#print axioms Family.triangle_lower
#print axioms triangle_iff
#print axioms extra_iff
end Bounds545.Rigid
